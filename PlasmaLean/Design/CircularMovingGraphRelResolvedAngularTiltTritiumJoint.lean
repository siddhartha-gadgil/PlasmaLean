/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumWidth

/-! # A common initial interval for all electric meters at high tritium rate -/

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

def CommonFit (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (r : Measurement dc) (δ η T : ℝ) : Prop :=
  Fits (electricJoules dc) (coefficient d₀ (α 0) (α 2)) η T ∧
  ∀ D : Set Space, MeasurableSet D → rim v w Λ δ ⊆ D → D ⊆ expand Λ v.W →
    ∀ E : Space, ‖E‖ = 1 → Fits (Sensor.measuredJoules dc D E r)
      (Sensor.price D E (affine d₀ (α 0) (α 2))) η T

theorem common_fit (h : Polarized d m C) (pδ : 0 < δ) (j : η ∈ Ioo (0:ℝ) 1)
    (p : ∀ i, 0 ≤ α i) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ᶠ y : ℝ in atTop,
    ∀ d' : BalancedPulse b W S w Λ L F hi (fun i z => rates α y i/z^3), ∀ r : Measurement d',
      CommonFit d r δ η (c/y) := by
  obtain ⟨R,_,c,q,B,_,k⟩ := h.all_timing pδ j
  refine ⟨c,q,?_⟩
  filter_upwards [six_rates α,eventually_gt_atTop 0] with y hy y₀
  intro d' r
  let β' := rates α y
  have u := rates_pos p y₀.le
  have i : 1 ≤ 1+β' 0+β' 2 :=
    (le_add_of_nonneg_right (u 0)).trans (le_add_of_nonneg_right (u 2))
  obtain ⟨f,w⟩ := k β' u d' r
  have l := clock_bounds R β'
  have b : c/y ≤ c* (1+β' 0+β' 2)/earlyClock R β'/(1+β' 0+β' 2) := by
    rw [w]
    exact div_le_div_of_nonneg_left q.1.le ((zero_lt_one.trans_le i).trans_le l.1)
      (l.2.trans_eq hy)
  exact ⟨fun _ a => f.total.early _ (Ioc_subset_Ioc_right b a),
    fun D z j i E n _ a => (f.windows D z j i E n).early _ (Ioc_subset_Ioc_right b a)⟩

/-- For a fixed launch the constants do not depend on the tritium
rate y or on which measured evolution was chosen. All readings share
the shorter interval. A single fixed reading excludes every interval
reaching K/y at large y and stays above tolerance until σ. -/
def Reciprocal (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (D : Set Space) (E : Space) (α : Fin 6 → ℝ) (δ η : ℝ) : Prop :=
  ∃ c ∈ Ioc (0:ℝ) 1, ∃ K > (0:ℝ), ∃ σ ∈ Ioc (0:ℝ) 1, ∀ᶠ y : ℝ in atTop,
    K/y ∈ Ioo (0:ℝ) σ ∧
    ∀ d' : BalancedPulse b W S w Λ L F hi (fun i z => rates α y i/z^3), ∀ r : Measurement d',
      let H := Sensor.price D E (affine d₀ (α 0) 0)
      let Y := Sensor.measuredJoules d' D E r
      0 < H ∧ CommonFit d₀ r δ η (c/y) ∧ Fits Y H η (c/y) ∧
      (∀ t ∈ Ico (K/y) σ, (1+η)*H*t^4 < Y t) ∧
      ∀ T, Fits Y H η T → T < K/y

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
