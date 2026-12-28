/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPlaneMaxwellSlice

/-! # Cancellation of the two tangential test derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Column Column.Change Column.Sheet Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open Cone (Tangent)
open scoped RealInnerProductSpace ContDiff ENNReal

variable (c : Coordinates) {T : ℝ} {D : Set Space} {φ : ℝ × Space → ℝ}

def side : Tangent →L[ℝ] Space := (matrix c).comp (ContinuousLinearMap.inl ℝ Tangent ℝ)

theorem point_side (v : Tangent) (z : ℝ) :
    c.point v z = side c v + c.point 0 z := by
  change matrix c (v,z) + c.origin = matrix c (v,0) + (matrix c (0,z) + c.origin)
  rw [← add_assoc,← map_add]
  simp

theorem side_cancel (k : IsCompact D) (h : Compact T D φ)
    {t : ℝ} (ht : t ∈ Icc 0 T) (z : ℝ) (w : Tangent) :
    Integrable (fun v => fderiv ℝ φ (t,c.point v z) (0,side c w)) ∧
      (∫ v, fderiv ℝ φ (t,c.point v z) (0,side c w)) = 0 := by
  let f := fun v => φ (t,c.point v z)
  have u : ContDiff ℝ 1 f := by
    have e : f = fun v => φ (t,side c v + c.point 0 z) := by
      funext v
      exact congrArg (fun x => φ (t,x)) (point_side c v z)
    rw [e]
    exact (h.smooth.of_le (by simp)).comp (contDiff_const.prodMk
      ((side c).contDiff.add contDiff_const))
  have s : HasCompactSupport f := by
    obtain ⟨R,q⟩ := in_bounds c k
    refine HasCompactSupport.intro (isCompact_closedBall (0:Tangent) R) ?_
    intro v hv
    exact by_contra fun a => h.support t ht _
      (fun j => hv (mem_closedBall_zero_iff.mpr (q v z j).1)) (subset_tsupport _ a)
  have eq (v : Tangent) : fderiv ℝ f v w = fderiv ℝ φ (t,c.point v z) (0,side c w) := by
    have a : HasFDerivAt (fun v => c.point v z) (side c) v := by
      rw [funext (fun y => point_side c y z)]
      exact (side c).hasFDerivAt.add_const _
    have d := (h.smooth.differentiable (by simp) (t,c.point v z)).hasFDerivAt
    have g := d.comp v ((hasFDerivAt_const (𝕜 := ℝ) t v).prodMk a)
    exact DFunLike.congr_fun g.fderiv w
  have j : Integrable (fderiv ℝ f) :=
    (u.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (s.fderiv ℝ)
  have l := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=volume)
    (f:=fun _ => (1:ℝ)) (g:=f) (v:=w) (by simp)
    (by simpa using j.apply_continuousLinearMap w)
    (by simpa using u.continuous.integrable_of_hasCompactSupport s)
    (fun _ _ => differentiableAt_const _) (fun x _ => u.differentiable one_ne_zero x)
  simp_rw [← eq]
  exact ⟨j.apply_continuousLinearMap w,by simpa using l⟩

theorem differential_split (φ : ℝ × Space → ℝ) (z : ℝ × ℝ) (v : Tangent)
    (a : ℝ) (b : Space) :
    fderiv ℝ φ (z.1,c.point v z.2) (a,c.O.symm b) =
      diff c φ v (1,0) z.1 z.2 * a + diff c φ v (0,normVec c) z.1 z.2 * b 2 +
        fderiv ℝ φ (z.1,c.point v z.2) (0,side c (lateral b)) := by
  have d : (a,c.O.symm b) = a • ((1,0) : ℝ × Space) + b 2 • (0,normVec c) +
      (0,side c (lateral b)) := by
    apply Prod.ext
    · simp
    change c.O.symm b = a • (0:Space) + b 2 • normVec c + side c (lateral b)
    rw [smul_zero,zero_add]
    exact (normal_displacement c b).symm
  rw [d,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,diff,diff]
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
