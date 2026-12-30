/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumThinning

/-! # A fixed-direction meter with strictly larger quartic-scale output -/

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

open Forms Contract

def Overshoots (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (D : Set Space) (E : Space) (R η : ℝ) : Prop :=
  ∀ {α : Fin 6 → ℝ} {θ : ℝ → Fin 6 → ℝ}, FastPath α θ → α 0 = R →
  ∀ {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}, Measurement dc →
  ∀ {device : ∀ t : ℝ, BalancedPulse b W S w Λ L F hi (fun i z => θ t i/z^3)}
    (lim : ∀ t, Measurement (device t)),
    ∀ᶠ t in 𝓝[>] (0:ℝ), (1+η)*Sensor.price D E (affine d₀ R 0)*t^4 <
      Sensor.measuredJoules (device t) D E (lim t) t

theorem overshoot (d₀ : BalancedPulse b W S w Λ L F hi rate) (j : U ⊆ D)
    (op : IsOpen U) (c : ∀ a, tsupport a ⊆ U → Cold d₀ a)
    (m : MeasurableSet D) (h : D ⊆ expand Λ v.W)
    (extra : ‖Sensor.probe D E (affine d₀ R 0)‖ <
      ‖Sensor.probe U E (affine d₀ R 0 - isolated d₀ 1)‖) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), Overshoots d₀ D E R η := by
  obtain ⟨K,u,l⟩ := exists_between extra
  have p := (norm_nonneg _).trans_lt u
  let H := Sensor.price D E (affine d₀ R 0)
  have q : 0 < pressureUnit * SI.light^3 / 8 := by
    norm_num [pressureUnit,Fusion.keV,SI.light]
  have r : H < pressureUnit * SI.light^3 / 8 * K^2 := by
    apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ u (norm_nonneg _)
      (by decide : 2 ≠ 0)) q)
    unfold H Sensor.price
    ring
  have s : Tendsto (fun η : ℝ => (1+η)*H) (𝓝[>] 0) (𝓝 H) := by
    have s : Continuous (fun η : ℝ => (1+η)*H) := by fun_prop
    simpa only [add_zero,one_mul] using s.continuousAt.continuousWithinAt
      (x:=0) (s:=Ioi 0) |>.tendsto
  filter_upwards [s.eventually (gt_mem_nhds r)] with η hη
  intro α θ f eq dc r device lim
  have w : ∀ᶠ t in 𝓝[>] (0:ℝ), K < ‖Sensor.probe U E (normalizedElectric (device t) t)‖ := by
    apply patch_lower op p.le l
    intro a ca ka y
    simpa only [eq] using f.tested d₀ r lim ca ka (c a y) E
  filter_upwards [w,Ioc_mem_nhdsGT (show 0 < (10:ℝ) by norm_num)] with t ht t₀
  have pt := t₀.1
  have k := ht.trans_le (projected_mono j _ _)
  have y := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ k p.le (by decide : 2 ≠ 0)) q
  rw [Sensor.measured_eq _ _ _ _ m h ⟨pt.le,t₀.2⟩,← lt_div_iff₀ (by positivity : 0 < t^4),
    directional_exact]
  exact lt_trans hη y

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
