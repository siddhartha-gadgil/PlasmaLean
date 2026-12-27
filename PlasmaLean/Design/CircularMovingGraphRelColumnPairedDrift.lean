/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPaired

/-! # Transport of the paired entropy by bounded measurable conservative drifts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped RealInnerProductSpace ContDiff

variable {V : Y → Y} {M : ℝ}

def pairedDrift (V : Y → Y) (x : Y × Y) := (V x.1,V x.2)

private theorem coefficient_int {F : Y × Y → (Y × Y →L[ℝ] ℝ)} (c : Continuous F)
    (k : HasCompactSupport F) {W : Y × Y → Y × Y} (m : Measurable W) (a : ∀ y, ‖W y‖ ≤ M) :
    Integrable (fun x => F x (W x)) := by
  have i : Integrable F := c.integrable_of_hasCompactSupport k
  have t : Measurable (fun x => F x (W x)) :=
    (show Continuous (fun y : (Y × Y →L[ℝ] ℝ) × (Y × Y) => y.1 y.2) by fun_prop).measurable.comp
      (c.measurable.prodMk m)
  refine (i.norm.mul_const M).mono' t.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  exact ((F x).le_opNorm _).trans (mul_le_mul_of_nonneg_left (a x) (norm_nonneg _))

theorem ZeroDiv.paired (v : ZeroDiv V) (m : Measurable V) (a : ∀ y, ‖V y‖ ≤ M) :
    ZeroDiv (pairedDrift V) := by
  intro f c k
  let A := fun x : Y × Y => (V x.1,(0:Y))
  let B := fun x : Y × Y => ((0:Y),V x.2)
  have p : 0 ≤ M := (norm_nonneg _).trans (a 0)
  have i := coefficient_int (c.continuous_fderiv one_ne_zero) (k.fderiv ℝ)
    (show Measurable A from (m.comp measurable_fst).prodMk measurable_const)
    (fun y => max_le (a y.1) (by simpa [A] using p))
  have j := coefficient_int (c.continuous_fderiv one_ne_zero) (k.fderiv ℝ)
    (show Measurable B from measurable_const.prodMk (m.comp measurable_snd))
    (fun y => max_le (by simpa [B] using p) (a y.2))
  unfold pairedDrift
  have e (x : Y × Y) : (V x.1,V x.2) = A x + B x := by simp [A,B]
  simp_rw [e,map_add]
  rw [integral_add i j]
  change (∫ x, fderiv ℝ f x (A x) ∂(volume : Measure Y).prod volume) +
    (∫ x, fderiv ℝ f x (B x) ∂(volume : Measure Y).prod volume) = 0
  rw [integral_prod_symm _ i,integral_prod _ j]
  have l (y : Y) : (∫ x, fderiv ℝ f (x,y) (A (x,y))) = 0 := by
    have s : HasCompactSupport (fun x => f (x,y)) := by
      apply HasCompactSupport.of_support_subset_isCompact (k.isCompact.image continuous_fst)
      exact fun x a => ⟨(x,y),subset_tsupport _ a,rfl⟩
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
      (v _ (c.comp (contDiff_id.prodMk contDiff_const)) s)
    erw [((c.differentiable one_ne_zero (x,y)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜:=ℝ) x).prodMk (hasFDerivAt_const y x))).fderiv]
    rfl
  have r (x : Y) : (∫ y, fderiv ℝ f (x,y) (B (x,y))) = 0 := by
    have s : HasCompactSupport (fun y => f (x,y)) := by
      apply HasCompactSupport.of_support_subset_isCompact (k.isCompact.image continuous_snd)
      exact fun y a => ⟨(x,y),subset_tsupport _ a,rfl⟩
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
      (v _ (c.comp (contDiff_const.prodMk contDiff_id)) s)
    erw [((c.differentiable one_ne_zero (x,y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id (𝕜:=ℝ) y))).fderiv]
    rfl
  simp_rw [l,r,integral_zero,add_zero]

theorem velocity_paired (e : ℝ) (i : Fin 6) {E B : ℝ → Space} {A : ℝ}
    (me : Measurable E) (mb : Measurable B)
    (a : ∀ z, ‖E z‖ ≤ A) (b : ∀ z, ‖B z‖ ≤ A) :
    ZeroDiv (pairedDrift (velocityField e E B i)) :=
  (velocity_conservative e i me mb a b).paired (velocity_meas e i me mb) (velocity_bound e i a b)

theorem phi_total {r : ℝ} (p : 0 < r) (d u v : ℝ) :
    fderiv ℝ (Function.uncurry phi) (r,d) (u,v) =
      -(m r d / r^2)*u + n r d*v := by
  let D := fderiv ℝ (Function.uncurry phi) (r,d)
  have c := ((phi_smooth p d).differentiableAt (by simp)).hasFDerivAt
  have a := (c.comp (g:=Function.uncurry phi) r ((hasFDerivAt_id (𝕜:=ℝ) r).prodMk (hasFDerivAt_const d r))).unique
    (phi_r p d).hasFDerivAt
  have b := (c.comp (g:=Function.uncurry phi) d ((hasFDerivAt_const r d).prodMk (hasFDerivAt_id (𝕜:=ℝ) d))).unique
    (phi_d p d).hasFDerivAt
  have i : D (u,0) = u * (-m r d / r^2) := DFunLike.congr_fun a u
  have j : D (0,v) = v * n r d := DFunLike.congr_fun b v
  change D (u,v) = _
  rw [show (u,v) = (u,0)+(0,v) by simp,map_add,i,j]
  ring

variable {R U : Y → ℝ} {W : Y × Y → ℝ}
    (η : ℝ) (c : ContDiff ℝ ∞ W) (k : HasCompactSupport W)
    (r : ContDiff ℝ ∞ R) (p : ∀ y, 0 < R y) (u : ContDiff ℝ ∞ U)

include r p u in
theorem entropy_derivative (x v : Y × Y) :
    fderiv ℝ (fun y : Y × Y => phi (R y.1) (increment η U y)) x v =
      -(m (R x.1) (increment η U x) / R x.1^2) * fderiv ℝ R x.1 v.1 +
      n (R x.1) (increment η U x) *
        ((fderiv ℝ U x.2 v.2 - fderiv ℝ U x.1 v.1) / η) := by
  have a := (r.differentiable (by simp) x.1).hasFDerivAt.comp x (hasFDerivAt_fst ..)
  have b := (increment_smooth η u).differentiable (by simp) x
  have h := ((phi_smooth (p x.1) (increment η U x)).differentiableAt (by simp)).hasFDerivAt
  erw [(h.comp x (a.prodMk b.hasFDerivAt)).fderiv]
  change fderiv ℝ (Function.uncurry phi) _ (fderiv ℝ R x.1 v.1,fderiv ℝ (increment η U) x v) = _
  rw [phi_total (p _)]
  have l := (u.differentiable (by simp) x.2).hasFDerivAt.comp x (hasFDerivAt_snd ..)
  have j := (u.differentiable (by simp) x.1).hasFDerivAt.comp x (hasFDerivAt_fst ..)
  unfold increment
  simp_rw [div_eq_inv_mul]
  erw [((l.sub j).const_mul η⁻¹).fderiv]
  rfl

include c k r p u
/-- The derivative of the reference scale has a positive sign after moving
the transport derivative off the entropy. No radial symmetry is used. -/
theorem paired_transport (z : ZeroDiv V) (me : Measurable V) (a : ∀ y, ‖V y‖ ≤ M) :
    let L := fun x : Y × Y => W x * n (R x.1) (increment η U x) *
      ((fderiv ℝ U x.2 (V x.2) - fderiv ℝ U x.1 (V x.1)) / η)
    let D := fun x : Y × Y => fderiv ℝ W x (pairedDrift V x) * phi (R x.1) (increment η U x)
    let H := fun x : Y × Y => W x * (m (R x.1) (increment η U x) / R x.1 ^ 2) *
      fderiv ℝ R x.1 (V x.1)
    Integrable L ∧ Integrable D ∧ Integrable H ∧
      (∫ x, L x) = -(∫ x, D x) + ∫ x, H x := by
  intro L D H
  let F := fun x : Y × Y => phi (R x.1) (increment η U x)
  let G := fun x : Y × Y => W x * (m (R x.1) (increment η U x) / R x.1 ^ 2)
  have cf : ContDiff ℝ ∞ F := paired_radial_smooth r (increment_smooth η u) p phi_smooth
  have cg : Continuous G := c.continuous.mul
    ((paired_radial_smooth r (increment_smooth η u) p m_smooth).continuous.div
      ((r.continuous.comp continuous_fst).pow 2) (fun x => pow_ne_zero _ (p x.1).ne'))
  have kg : HasCompactSupport G := k.mul_right
  have mv : Measurable (pairedDrift V) := (me.comp measurable_fst).prodMk (me.comp measurable_snd)
  have bv : ∀ x, ‖pairedDrift V x‖ ≤ M := fun x => max_le (a _) (a _)
  have t : Integrable (fun x => W x * fderiv ℝ F x (pairedDrift V x)) :=
    coefficient_int (c.continuous.smul (cf.continuous_fderiv (by simp))) k.smul_right mv bv
  have j : Integrable (fun x => F x * fderiv ℝ W x (pairedDrift V x)) :=
    coefficient_int (cf.continuous.smul (c.continuous_fderiv (by simp))) (k.fderiv ℝ).smul_left mv bv
  have h : Integrable H := by
    have l : Integrable (fun x => G x * fderiv ℝ (fun y : Y × Y => R y.1) x (pairedDrift V x)) :=
      coefficient_int (cg.smul ((r.comp contDiff_fst).continuous_fderiv (by simp)))
        kg.smul_right mv bv
    refine l.congr (Eventually.of_forall fun x => ?_)
    change G x * fderiv ℝ (R ∘ (Prod.fst : Y × Y → Y)) x (pairedDrift V x) = H x
    erw [((r.differentiable (by simp) x.1).hasFDerivAt.comp x (hasFDerivAt_fst ..)).fderiv]
    rfl
  have e : D = fun x => F x * fderiv ℝ W x (pairedDrift V x) := funext fun _ => mul_comm _ _
  have l : L = fun x => W x * fderiv ℝ F x (pairedDrift V x) + H x := by
    funext x
    unfold F H L
    rw [entropy_derivative η r p u]
    simp only [pairedDrift]
    ring
  rw [l,e,integral_add t h,(z.paired me a).parts (c.of_le (by simp)) (cf.of_le (by simp))
    (Or.inl k) t j]
  exact ⟨t.add h,j,h,rfl⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
