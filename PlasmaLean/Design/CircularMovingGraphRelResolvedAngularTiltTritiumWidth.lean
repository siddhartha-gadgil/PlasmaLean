/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumThreshold

/-! # Failure of every longer initial interval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Tritium
open _root_.PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Relaxation Conduction.Transit.Heat Sample Transport Rel.Average
open Rel.Transfer Rel.Kernel.Local.Reaction
variable {a h g : Space → ℝ} {i : Fin 6}

variable {β' : Fin 6 → ℝ} {dd : BalancedPulse b W S w Λ L F hi (fun i z => β' i/z^3)}
  {r : Measurement dc} {r' : Measurement dd} {U : Set Space} {H : Species.Phase → ℝ}

variable {G G' : Space → Space → ℝ} {C R : ℝ}

variable {σ : ℝ}

variable {θ : ℝ → Fin 6 → ℝ}
    {device : ∀ t : ℝ, BalancedPulse b W S w Λ L F hi (fun i z => θ t i/z^3)}

open Sensor
variable {E : Space}

variable {η : ℝ} {m : ℝ → ℝ}

def Fits (Y : ℝ → ℝ) (H η T : ℝ) :=
  ∀ t ∈ Ioc (0:ℝ) T, |Y t - H*t^4| ≤ η*(H*t^4)

theorem Fits.misses {Y : ℝ → ℝ} {H : ℝ}
    (f : Fits Y H η T) (p : 0 < t) (g : (1+η)*H*t^4 < Y t) : T < t := by
  by_contra! h
  have a := (abs_le.mp (f t ⟨p,h⟩)).2
  linarith

theorem Threshold.late (j : Threshold d D E α η) :
    ∃ K > (0:ℝ), ∃ σ ∈ Ioc (0:ℝ) 1, ∀ᶠ y : ℝ in atTop, K/y ∈ Ioo (0:ℝ) σ ∧
    ∀ d' : BalancedPulse b W S w Λ L F hi (fun i z => rates α y i/z^3), ∀ r : Measurement d',
      let H := Sensor.price D E (affine d (α 0) 0)
      let Y := Sensor.measuredJoules d' D E r
      (∀ t ∈ Ico (K/y) σ, (1+η)*H*t^4 < Y t) ∧
      ∀ T, Fits Y H η T → T < K/y := by
  obtain ⟨K,p,σ,q,f⟩ := j
  have h := lt_min q zero_lt_one
  refine ⟨K,p,min σ 1,⟨h,min_le_right ..⟩,?_⟩
  filter_upwards [eventually_gt_atTop (K/min σ 1),eventually_gt_atTop 0] with y w py
  have i : K/y ∈ Ioo (0:ℝ) (min σ 1) := by
    refine ⟨div_pos p py,(div_lt_iff₀ py).mpr ?_⟩
    rw [mul_comm]
    exact (div_lt_iff₀ h).mp w
  have k (t : ℝ) (ht : t ∈ Ico (K/y) (min σ 1)) : Crosses d D E α η t y := by
    apply f t ⟨i.1.trans_le ht.1,(lt_min_iff.mp ht.2).1⟩ _ py.le
    rw [mul_comm]
    exact (div_le_iff₀ py).mp ht.1
  refine ⟨i,?_⟩
  intro d' r H Y
  exact ⟨fun t ht => k t ht r,fun T u => u.misses i.1 (k _ ⟨le_rfl,i.2⟩ r)⟩

theorem six_rates (α : Fin 6 → ℝ) :
    ∀ᶠ y : ℝ in atTop, Angular.six (rates α y) = y := by
  filter_upwards [eventually_ge_atTop (Angular.six α),eventually_ge_atTop 0] with y l p
  refine le_antisymm (max_le ?_ ?_) ?_
  · exact (six_le α).trans l
  · apply (pi_norm_le_iff_of_nonneg p).mpr
    intro i
    by_cases k : i = 1
    · rw [rates,ite_eq_left k,Real.norm_of_nonneg p]
    rw [rates,ite_eq_right k]
    exact (norm_le_pi_norm α i).trans ((le_max_right ..).trans l)
  exact six_slot (rates α y) 1

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
