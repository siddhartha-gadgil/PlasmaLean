/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumAxisCompare

/-! # Low-energy birth sign along a specified axis -/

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

theorem Fuel.aligned (a : Fuel D T g j) (w : Weight f)
    (d : feed P u 0 =ᵐ[Reaction.cap] D) (t : feed P u 1 =ᵐ[Reaction.cap] T)
    (k : κ ∈ Ioc (0:ℝ) 1) (unit : ‖e‖ = 1) (proj : κ*‖j‖ ≤ ⟪j,e⟫)
    (iso : ∀ p q : Space, ‖p‖ = ‖q‖ → |T p - T q| ≤ κ / 24 * T q) :
    ‖j‖ * reading (Reaction.density P Local.alpha u) e f ≤
      κ / 2 * reading (Reaction.density P Local.alpha u) j f := by
  rw [w.reading_eq j P u d t,w.reading_eq e P u d t,← sub_nonpos]
  have b := Axis.compare_nonpos a w P (Axis.separation k unit proj) k.1.le iso
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_sub ((Axis.signed_int a w P e).const_mul _)
      ((Axis.signed_int a w P j).const_mul _)]
  refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ ?_)) b
  rintro ⟨p,q⟩
  simp only [signed,pairDensity,Pi.mul_apply]
  rw [w.axial p q e,w.axial p q j,w.axial p q (Axis.probe j e κ)]
  simp only [Axis.probe,inner_sub_right,real_inner_smul_right]
  ring

/-- A nearly isotropic tritium profile controls the low-energy signal along
every direction with the specified positive projection on the local current. -/
theorem Fuel.direction (a : Fuel D T g j) (h : 0 < P.q)
    (d : feed P u 0 =ᵐ[Reaction.cap] D) (t : feed P u 1 =ᵐ[Reaction.cap] T)
    (j₀ : j ≠ 0) (k : κ ∈ Ioc (0:ℝ) 1) (unit : ‖e‖ = 1)
    (proj : κ*‖j‖ ≤ ⟪j,e⟫)
    (iso : ∀ p q : Space, ‖p‖ = ‖q‖ → |T p - T q| ≤ κ / 24 * T q) :
    Sign (Reaction.density P Local.alpha u) e := by
  have b := a.sign h d t
  have m : 0 < κ/2 := half_pos k.1
  have n := norm_pos_iff.mpr j₀
  constructor
  · apply (mul_lt_mul_iff_right₀ n).mp
    rw [mul_zero]
    exact lt_of_le_of_lt (a.aligned lowBand_weight d t k unit proj iso)
      (mul_neg_of_pos_of_neg m b.strict)
  intro f i z p u
  apply (mul_le_mul_iff_right₀ n).mp
  rw [mul_zero]
  exact (a.aligned ⟨i,z,p,u⟩ d t k unit proj iso).trans
    (mul_nonpos_of_nonneg_of_nonpos m.le (b.low f i z p u))

end Helium

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
