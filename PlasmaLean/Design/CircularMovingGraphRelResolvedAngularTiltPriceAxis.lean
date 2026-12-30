/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceForce

/-! # At most one exceptional axis across all dilute bands -/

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


namespace Sensor

theorem cross_dot (J B e f : Space) :
    ⟪Fields.cross J B,Fields.cross e f⟫ = ⟪e,J⟫ * ⟪f,B⟫ - ⟪f,J⟫ * ⟪e,B⟫ := by
  simp [PiLp.inner_apply,Fin.sum_univ_three,Fields.cross,crossProduct]
  ring

theorem axis_eq {e f : Space} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (z : Fields.cross e f = 0) : e = f ∨ e = -f := by
  have a := cross_dot e f e f
  rw [z,inner_zero_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,he,hf,
    real_inner_comm e f] at a
  have b : (⟪e,f⟫-1)*(⟪e,f⟫+1) = 0 := by linarith
  rcases mul_eq_zero.mp b with b|b
  · left
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_sub_sq_real,he,hf]
    linarith
  right
  rw [← add_eq_zero_iff_eq_neg]
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_add_sq_real,he,hf]
  linarith

theorem smaller {r : ℝ} {e : Space} (l : r ≤ δ)
    (i : Perpendicular d (rim v w Λ δ) e) :
    Perpendicular d (rim v w Λ r) e := by
  apply ae_restrict_of_ae_restrict_of_subset _ i
  exact preimage_mono (Ioc_subset_Ioc_right l)

/-- The exceptional axis is the same even if the two bands have
different widths. The proof uses nonvanishing of the force projected
onto the cross product of two putative exceptional directions. -/
theorem at_most_one_axis {e f : Space} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    {r : ℝ} (p : 0 < δ) (q : 0 < r)
    (i : Perpendicular d (rim v w Λ δ) e)
    (j : Perpendicular d (rim v w Λ r) f) : e = f ∨ e = -f := by
  apply axis_eq he hf
  by_contra z
  let g := Fields.cross e f
  have hg : 0 < ‖g‖ := norm_pos_iff.mpr z
  have h : ‖‖g‖⁻¹ • g‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖g‖⁻¹),inv_mul_cancel₀ hg.ne']
  have l := force_occurs (d:=d) h (lt_min p q)
  obtain ⟨z,a,h₁,h₂⟩ := (l.and_eventually
    ((smaller (min_le_left δ r) i).and (smaller (min_le_right δ r) j))).exists
  apply a
  rw [real_inner_smul_right,cross_dot,h₁,h₂]
  ring

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
