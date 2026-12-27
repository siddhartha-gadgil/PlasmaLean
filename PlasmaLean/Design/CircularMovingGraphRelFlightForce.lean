/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphVelocityAverageTest
public import PlasmaLean.Design.CircularMovingGraphRelFlightVelocity
import Mathlib.Analysis.InnerProductSpace.Trace


/-! # Relativistic Lorentz driver -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight
open Set MeasureTheory

open scoped NNReal

open Fields Collision Average
open scoped RealInnerProductSpace
abbrev Point := Space × Space

/-- Time-continuous field with a jointly continuous and bounded spatial derivative. -/
structure Field where
  val : ℝ → Space → Space
  cont : Continuous (Function.uncurry val)
  diff : ∀ t, Differentiable ℝ (val t)
  joint : Continuous (fun p : ℝ × Space => fderiv ℝ (val p.1) p.2)
  bound : ℝ
  nonneg : 0 ≤ bound
  size : ∀ t x, ‖val t x‖ ≤ bound
  deriv : ∀ t x, ‖fderiv ℝ (val t) x‖ ≤ bound

def force (m q : ℝ) (E B : Field) (t : ℝ) (x : Point) : Point :=
  (V m x.2, q • (E.val t x.1 + cross (V m x.2) (B.val t x.1)))

variable {m : ℝ} (q : ℝ) (E B : Field)

def forceD (m q : ℝ) (E B : Field) (t : ℝ) (x : Point) : Point →L[ℝ] Point :=
  let a := (fderiv ℝ (V m) x.2).comp (ContinuousLinearMap.snd ℝ Space Space)
  let b := (fderiv ℝ (B.val t) x.1).comp (ContinuousLinearMap.fst ℝ Space Space)
  let e := (fderiv ℝ (E.val t) x.1).comp (ContinuousLinearMap.fst ℝ Space Space)
  a.prod (q • (e + ((crossBilinear (V m x.2)).comp b +
    (crossBilinear.flip (B.val t x.1)).comp a)))

theorem force_deriv (hm : 0 < m) (t : ℝ) (x : Point) :
    HasFDerivAt (force m q E B t) (forceD m q E B t x) x := by
  have u := ((V_smooth hm).differentiable (by simp) x.2).hasFDerivAt.comp x
    (ContinuousLinearMap.snd ℝ Space Space).hasFDerivAt
  have v := (B.diff t x.1).hasFDerivAt.comp x (ContinuousLinearMap.fst ℝ Space Space).hasFDerivAt
  have e := (E.diff t x.1).hasFDerivAt.comp x (ContinuousLinearMap.fst ℝ Space Space).hasFDerivAt
  exact u.prodMk ((e.add ((crossBilinear.hasFDerivAt.comp x u).clm_apply v)).const_smul q)
private theorem block_trace (L : Point →ₗ[ℝ] Point) :
    LinearMap.trace ℝ Point L =
      LinearMap.trace ℝ Space ((LinearMap.fst ℝ Space Space).comp (L.comp (LinearMap.inl ℝ Space Space))) +
      LinearMap.trace ℝ Space ((LinearMap.snd ℝ Space Space).comp (L.comp (LinearMap.inr ℝ Space Space))) := by
  rw [LinearMap.trace_comp_comm',LinearMap.trace_comp_comm' _
    (LinearMap.snd ℝ Space Space),← map_add]
  congr 1
  apply LinearMap.ext
  intro y
  change L y = L (y.1,0) + L (0,y.2)
  rw [← map_add]; simp

private theorem cross_trace (B : Space) :
    LinearMap.trace ℝ Space (crossBilinear.flip B).toLinearMap = 0 := by
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ Space)]
  exact Finset.sum_eq_zero fun j _ => inner_cross_left_self _ _

theorem force_trace (hm : 0 < m) (t : ℝ) (x : Point) :
    LinearMap.trace ℝ Point (fderiv ℝ (force m q E B t) x).toLinearMap = 0 := by
  rw [(force_deriv q E B hm t x).fderiv,block_trace]
  let L := (forceD m q E B t x).toLinearMap
  have a : (LinearMap.fst ℝ Space Space).comp (L.comp (LinearMap.inl ℝ Space Space)) = 0 := by
    ext w
    simp [L,forceD]
  let A := (crossBilinear.flip (B.val t x.1)).toLinearMap
  let d := (fderiv ℝ (fun y => (H m y)⁻¹) x.2).toLinearMap
  have b : (LinearMap.snd ℝ Space Space).comp (L.comp (LinearMap.inr ℝ Space Space)) =
      q • ((H m x.2)⁻¹ • A + d.smulRight (A x.2)) := by
    apply LinearMap.ext
    intro w
    change q • (fderiv ℝ (E.val t) x.1 0 + (crossBilinear (V m x.2)
      (fderiv ℝ (B.val t) x.1 0) + A (fderiv ℝ (V m) x.2 w))) = _
    simp [velocity_deriv hm,d]
  have tr : LinearMap.trace ℝ Space A = 0 := cross_trace _
  have dr : d (A x.2) = 0 := radial_zero hm _ _
  rw [a,b,map_zero,map_smul,map_add,map_smul,LinearMap.trace_smulRight,tr,dr]
  simp

theorem force_joint (hm : 0 < m) :
    Continuous (fun y : ℝ × Point => fderiv ℝ (force m q E B y.1) y.2) := by
  simp_rw [fun t x => (force_deriv q E B hm t x).fderiv]
  rw [continuous_clm_apply]
  intro z
  have a := (V_smooth hm).continuous_fderiv (by simp)
  have pos : Continuous (fun x : ℝ × Point => (x.1,x.2.1)) := by fun_prop
  have mom : Continuous (fun x : ℝ × Point => x.2.2) := by fun_prop
  have g := (a.comp mom).clm_apply (continuous_const (y := z.2))
  have l := ((B.joint.comp pos).clm_apply (continuous_const (y := z.1)))
  have e := ((E.joint.comp pos).clm_apply (continuous_const (y := z.1)))
  exact g.prodMk (continuous_const.smul (e.add
    (((crossBilinear.continuous.comp ((continuous_V hm).comp mom)).clm_apply l).add
      ((crossBilinear.flip.continuous.comp (B.cont.comp pos)).clm_apply g))))

theorem Field.lip (t : ℝ) (x y : Space) :
    ‖E.val t x - E.val t y‖ ≤ E.bound * ‖x-y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => E.diff t z)
    (fun z _ => E.deriv t z) (mem_univ y) (mem_univ x)

def cost (m q : ℝ) (E B : Field) :=
  max (2/m) (|q| * (E.bound + (2/m * B.bound + B.bound)))

theorem force_bound (hm : 0 < m) (t : ℝ) (x y : Point) :
    ‖force m q E B t x - force m q E B t y‖ ≤ cost m q E B * ‖x-y‖ := by
  have l : ‖x.1-y.1‖ ≤ ‖x-y‖ := norm_fst_le (x-y)
  have r : ‖x.2-y.2‖ ≤ ‖x-y‖ := norm_snd_le (x-y)
  have d := (velocity_diff hm x.2 y.2).trans (mul_le_mul_of_nonneg_left r (by positivity))
  have c : cross (V m x.2) (B.val t x.1) - cross (V m y.2) (B.val t y.1) =
      cross (V m x.2-V m y.2) (B.val t x.1) + cross (V m y.2) (B.val t x.1-B.val t y.1) := by
    change crossBilinear _ _ - crossBilinear _ _ = crossBilinear _ _ + crossBilinear _ _
    simp only [map_sub]; simp
  have u := (norm_cross_le _ _).trans (mul_le_mul d (B.size t x.1)
    (norm_nonneg _) (by positivity))
  have w := (norm_cross_le (V m y.2) _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (V_bound hm y.2)).trans ((B.lip t x.1 y.1).trans (mul_le_mul_of_nonneg_left l B.nonneg)))
  rw [Prod.norm_def]
  refine max_le (d.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  simp only [force,Prod.snd_sub,← smul_sub,norm_smul,Real.norm_eq_abs,add_sub_add_comm,c]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_add_le ..).trans ((add_le_add ((E.lip t x.1 y.1).trans
    (mul_le_mul_of_nonneg_left l E.nonneg)) ((norm_add_le ..).trans (add_le_add u w))).trans_eq ?_)
  ring

/-- The complete nonautonomous relativistic Lorentz driver. -/
def lorentz (hm : 0 < m) : Driver Point where
  v := force m q E B
  K := ⟨cost m q E B,(by positivity : 0 ≤ 2/m).trans (le_max_left _ _)⟩
  time x := continuous_const.prodMk ((continuous_const (y := q)).smul
    ((E.cont.comp (continuous_id.prodMk (continuous_const (y := x.1)))).add
      ((crossBilinear (V m x.2)).continuous.comp
        (B.cont.comp (continuous_id.prodMk (continuous_const (y := x.1)))))))
  lip t := LipschitzWith.of_dist_le_mul (fun x y => by
    rw [dist_eq_norm,dist_eq_norm]; exact force_bound q E B hm t x y)
  diff t x := (force_deriv q E B hm t x).differentiableAt
  joint := force_joint q E B hm
  trace := force_trace q E B hm
