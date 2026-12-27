/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnRotation
public import PlasmaLean.Design.CircularMovingGraphRelColumnModulusProduct
public import PlasmaLean.Design.CircularMovingGraphRelColumnAverageTest
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Angular commutator cancellation by a reflection fixing the central momentum -/
@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped RealInnerProductSpace ContDiff
open AngleTest Rel.Kernel

variable {ν k : Space → ℝ} {b : ℝ}

theorem rot_translate (c : Differentiable ℝ k) (i : Fin 3) (p q : Space) :
    rot i (fun x => k (x-q)) p = fderiv ℝ k (p-q) (axisVelocity i p) := by
  erw [rot_fderiv (c.comp (differentiable_id.sub_const q))]
  erw [((c (p-q)).hasFDerivAt.comp p ((hasFDerivAt_id (𝕜:=ℝ) p).sub_const q)).fderiv]
  rfl

/-- Reflection in the central line preserves both radial factors while reversing
the rotation tangent. The cancellation itself needs no rate regularity. -/
theorem angular_cancel (i : Fin 3) (p : Space) (c : Differentiable ℝ k)
    (rk : ∀ x y, ‖x‖ = ‖y‖ → k x = k y) (rν : ∀ x y, ‖x‖ = ‖y‖ → ν x = ν y) :
    (∫ u, (ν (p-u) - ν p) * fderiv ℝ k u (axisVelocity i p)) = 0 := by
  let S := ℝ ∙ p
  let R := S.reflection
  have rp : R p = p := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_span_singleton_self _)
  have ra : R (axisVelocity i p) = -axisVelocity i p := by
    apply Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    fin_cases i <;> simp [axisVelocity,PiLp.inner_apply,Fin.sum_univ_succ] <;> ring
  have eq : k ∘ R = k := funext fun x => rk _ _ (R.norm_map x)
  have d (u : Space) : fderiv ℝ k (R u) (axisVelocity i p) =
      - fderiv ℝ k u (axisVelocity i p) := by
    have g := ((c (R u)).hasFDerivAt.comp u R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt)
    change HasFDerivAt (k ∘ R) _ u at g
    rw [eq] at g
    rw [g.fderiv]
    change _ = - fderiv ℝ k (R u) (R (axisVelocity i p))
    rw [ra,map_neg,neg_neg]
  let f := fun u => (ν (p-u) - ν p) * fderiv ℝ k u (axisVelocity i p)
  have h : (fun u => f (R u)) = fun u => -f u := by
    funext u
    have a : ν (p-R u) = ν (p-u) := rν _ _ (by
      simpa only [map_sub,rp] using R.norm_map (p-u))
    simp only [f,a,d,mul_neg]
  have a := R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding f
  rw [h,integral_neg] at a
  change (∫ u, f u) = 0
  linarith

def AwayBound (ν : Space → ℝ) :=
  ∀ s : Set Space, IsCompact s → (0:Space) ∉ s → ∃ C : ℝ, ∀ q ∈ s, ‖ν q‖ ≤ C

theorem angular_integrable (i : Fin 3) {p : Space} (l : b < ‖p‖)
    (c : ContDiff ℝ 1 k) (s : ∀ u, b ≤ ‖u‖ → k u = 0)
    (m : Measurable ν) (a : AwayBound ν) :
    Integrable (fun u => (ν (p-u) - ν p) * fderiv ℝ k u (axisVelocity i p)) := by
  have hk : tsupport k ⊆ closedBall 0 b := by
    apply closure_minimal _ isClosed_closedBall
    exact fun x hx => mem_closedBall_zero_iff.mpr (le_of_not_gt fun h => hx (s x h.le))
  have sk : HasCompactSupport k := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) hk
  obtain ⟨C,h⟩ := a (closedBall p b) (isCompact_closedBall _ _) (by
    rw [mem_closedBall,dist_zero_left]; exact not_le.mpr l)
  let g := fun u => fderiv ℝ k u (axisVelocity i p)
  have j : Integrable (fderiv ℝ k) :=
    (c.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (sk.fderiv ℝ)
  have jg : Integrable g := j.apply_continuousLinearMap _
  refine (jg.norm.const_mul (|C| + ‖ν p‖)).mono'
    (((m.comp (measurable_const.sub measurable_id)).sub measurable_const).aestronglyMeasurable.mul
      jg.aestronglyMeasurable) (Eventually.of_forall fun u => ?_)
  by_cases t : u ∈ closedBall (0:Space) b
  · have w : p-u ∈ closedBall p b := by
      simpa [mem_closedBall,dist_eq_norm] using t
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
      (add_le_add_left ((h _ w).trans (le_abs_self _)) _)) (norm_nonneg _)
  have z := fderiv_of_notMem_tsupport ℝ (mt (@hk u) t)
  simp [g,z]

theorem angular_mean (i : Fin 3) {p : Space} (l : b < ‖p‖)
    (c : ContDiff ℝ 1 k) (s : ∀ u, b ≤ ‖u‖ → k u = 0)
    (rk : ∀ x y, ‖x‖ = ‖y‖ → k x = k y)
    (m : Measurable ν) (a : AwayBound ν) (rν : ∀ x y, ‖x‖ = ‖y‖ → ν x = ν y) :
    Integrable (fun q => (ν q - ν p) * rot i (fun x => k (x-q)) p) ∧
    (∫ q, (ν q - ν p) * rot i (fun x => k (x-q)) p) = 0 := by
  have d := c.differentiable one_ne_zero
  simp_rw [rot_translate d]
  let g := fun u => (ν (p-u) - ν p) * fderiv ℝ k u (axisVelocity i p)
  have e : (fun q => (ν q - ν p) * fderiv ℝ k (p-q) (axisVelocity i p)) =
      fun q => g (p-q) := by simp [g]
  rw [e,integral_sub_left_eq_self]
  exact ⟨(angular_integrable i l c s m a).comp_sub_left p,angular_cancel i p d rk rν⟩

theorem rectangle_angular_mean {δ : ℝ} (pd : 0 < δ) (pb : 0 < b) (i : Fin 3)
    {x : Y} (l : b < ‖x.2‖) (m : Measurable ν) (a : AwayBound ν)
    (rν : ∀ p q, ‖p‖ = ‖q‖ → ν p = ν q) :
    Integrable (fun u : Y => (ν (x.2-u.2) - ν x.2) *
      fderiv ℝ (rectangle δ b) u (0,axisVelocity i x.2)) ∧
    (∫ u : Y, (ν (x.2-u.2) - ν x.2) *
      fderiv ℝ (rectangle δ b) u (0,axisVelocity i x.2)) = 0 := by
  have c : ContDiff ℝ 1 (bump (X:=Space) b) := (bump_smooth b).of_le (by simp)
  have d := c.differentiable one_ne_zero
  let g := fun u => (ν (x.2-u) - ν x.2) * fderiv ℝ (bump b) u (axisVelocity i x.2)
  have eq (u : Y) : (ν (x.2-u.2) - ν x.2) *
      fderiv ℝ (rectangle δ b) u (0,axisVelocity i x.2) = bump δ u.1 * g u.2 := by
    have h := ((rectangle_smooth δ b).differentiable (by simp) u).hasFDerivAt.comp u.2
      ((hasFDerivAt_const (𝕜:=ℝ) u.1 u.2).prodMk (hasFDerivAt_id (𝕜:=ℝ) u.2))
    have j := h.unique ((d u.2).hasFDerivAt.const_mul (bump δ u.1))
    have r := DFunLike.congr_fun j (axisVelocity i x.2)
    change fderiv ℝ (rectangle δ b) u (0,axisVelocity i x.2) =
      bump δ u.1 * fderiv ℝ (bump b) u.2 (axisVelocity i x.2) at r
    rw [r,mul_left_comm]
  rw [funext eq]
  have gi : Integrable g := angular_integrable i l c (fun _ h => bump_off pb h) m a
  have ji : Integrable (bump (X:=ℝ) δ) :=
    (bump_smooth δ).continuous.integrable_of_hasCompactSupport (bump_compact pd)
  refine ⟨ji.mul_prod gi,?_⟩
  have z : (∫ u, g u) = 0 := angular_cancel i x.2 d (fun _ _ h => bump_radial b h) rν
  exact (integral_prod_mul (μ:=volume) (ν:=volume) (bump δ) g).trans (by rw [z,mul_zero])

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
