/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableNormal

/-! # Distance comparability for finite-regularity physical pressure levels -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer
open MeteredRun Conduction Planar.Kinetic
namespace Orbit.Magnetic
namespace Interface
open InnerProductSpace
variable {O V : Set Space} {b : Dilute.FirstFlux.Surface O}
    {d : Space → ℝ} {x y n : Space} {R K δ : ℝ}

theorem increment (g : Level b d) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ frontier O, ∀ y : Space,
      |d y - ⟪gradient d x,y-x⟫| ≤ K * ‖y-x‖^2 := by
  obtain ⟨K,p,h⟩ := bounded_slope (g.smooth.fderiv_right (by norm_num)) (g.compact.fderiv ℝ)
  refine ⟨K,p,?_⟩
  intro x hx y
  have e : d x = 0 := by rw [g.front] at hx; obtain ⟨q,rfl⟩ := hx; exact g.vanishing q
  have l (z : Space) (hz : z ∈ closedBall x ‖y-x‖) :
      ‖fderiv ℝ d z - fderiv ℝ d x‖ ≤ K * ‖y-x‖ :=
    (h x z).trans (mul_le_mul_of_nonneg_left ((dist_eq_norm z x).symm.le.trans
      (mem_closedBall.mp hz)) p.le)
  have a := Convex.norm_image_sub_le_of_norm_fderiv_le'
    (𝕜:=ℝ) (x:=x) (y:=y) (f:=d) (φ:=fderiv ℝ d x)
    (fun z _ => g.smooth.differentiable (by norm_num) z) l
    (convex_closedBall x ‖y-x‖)
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall.mpr (dist_eq_norm y x).le)
  rw [inner_gradient_left]
  rw [e,sub_zero,Real.norm_eq_abs,mul_assoc,← sq] at a
  exact a

def scaledLevel (d : Space → ℝ) := fun z => 2*d z

theorem scaled_regular (g : Level b d) : ContDiff ℝ 2 (scaledLevel d) :=
  contDiff_const.mul (g.smooth.of_le (by norm_num))

theorem scaled_front (g : Level b d) (q : Plane) : scaledLevel d (b.F q) = 0 := by
  rw [scaledLevel,g.vanishing,mul_zero]

theorem neighborhood (g : Level b d) :
    frontier O ⊆ near_level b.F (scaledLevel d) := by
  obtain ⟨K,p,h⟩ := increment g
  let r := (2*K)⁻¹
  have pr : 0 < r := by unfold r; positivity
  refine (self_subset_thickening pr (frontier O)).trans <|
    interior_maximal ?_ isOpen_thickening
  intro x hx
  obtain ⟨z,hz,m⟩ := mem_thickening_iff.mp hx
  obtain ⟨y,hy,u,t⟩ := nearest g x
  have a := h y hy x
  have e : ‖x-y‖ < (2*K)⁻¹ := (dist_eq_norm _ _).symm.trans_lt ((u _ hz).trans_lt m)
  rw [← one_div,lt_div_iff₀ (by positivity : 0 < 2*K)] at e
  have l := mul_le_mul_of_nonneg_right e.le (norm_nonneg (x-y))
  have w : ‖x-y‖ ≤ |d x| + K*‖x-y‖^2 := t.trans (by
    have b := abs_add_le (d x) (-(d x - ⟪gradient d y,x-y⟫))
    rw [show d x + -(d x - ⟪gradient d y,x-y⟫) = ⟪gradient d y,x-y⟫ by ring,abs_neg] at b
    exact b.trans (add_le_add le_rfl a))
  refine ⟨y,g.front ▸ hy,?_⟩
  rw [dist_eq_norm,scaledLevel,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  linarith only [l,w]

end Interface
end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
