/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumAxisGeometry
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumAxisBilinear

/-! # Swap the strong and weak quadratic test directions -/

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


namespace Exposure


namespace Helium

open LaunchStress
open Bath (Direction)
open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open Rel.Collision (Incident)

variable {p q j e l : Space} {κ : ℝ} {f : ℝ → ℝ}
  {D T g : Space → ℝ} {P : Parameters} {u : Cell}

namespace Axis

/-- Exchange probe components by one simultaneous reflection of both fuel
momenta. The weaker component is recovered with the same discount on
either side. Degeneracy of the weaker component costs nothing. -/
theorem swap (w : Weight f) (k : 0 ≤ κ) (u v : Space)
    (h : (1+κ/24)*‖v‖^2 ≤ ‖u‖^2) :
    ∃ (R : Space ≃ₗᵢ[ℝ] Space) (a : ℝ), 0 ≤ a ∧ a*(1+κ/24) ≤ 1 ∧
      ∀ p q : Space, paired f v (R p) (R q) = a * paired f u p q ∧
        paired f v p q = a * paired f u (R p) (R q) := by
  by_cases hv : v = 0
  · exact ⟨LinearIsometryEquiv.refl ℝ Space,0,le_rfl,by simp,
      fun _ _ => by simp [hv,w.paired_zero]⟩
  have hu : u ≠ 0 := by
    have b : 0 < ‖u‖^2 := lt_of_lt_of_le (by positivity) h
    exact fun e => by simp [e] at b
  obtain ⟨R,l,m⟩ := exchange hu hv
  let t := ‖v‖ / ‖u‖
  have z : R (t • u) = v := by
    rw [map_smul,l,smul_smul,show t * (‖u‖/‖v‖) = 1 by
      exact (div_mul_div_cancel₀ (norm_ne_zero_iff.mpr hu)).trans
        (div_self (norm_ne_zero_iff.mpr hv)),one_smul]
  refine ⟨R,t^2,sq_nonneg _,?_,?_⟩
  · unfold t
    rw [div_pow,div_mul_eq_mul_div,div_le_one (by positivity : 0 < ‖u‖^2),
      mul_comm]
    exact h
  intro p q
  have d := w.paired_cov R (t • u) p q
  rw [z,w.paired_smul] at d
  have e := w.paired_cov R v p q
  rw [m,w.paired_smul] at e
  exact ⟨d,e.symm⟩

theorem relative {x y a : ℝ} (ha : 0 ≤ a) (m : a*(1+κ/24) ≤ 1)
    (y₀ : 0 ≤ y) (h : |x-y| ≤ κ/24*y) : a*x ≤ y := by
  have u : x ≤ (1+κ/24)*y := by linarith only [(abs_le.mp h).2]
  refine (mul_le_mul_of_nonneg_left u ha).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left y₀ m

end Axis

end Helium

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
