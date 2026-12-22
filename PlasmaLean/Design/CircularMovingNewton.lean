/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingLayerDipole
public import PlasmaLean.Theory.Fields.QSBallEstimate

/-! # Regularized Newtonian potential -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newtonian
open Fields Set Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace
open Fields.QSRank Forms Vacuum


def potential (u : ℝ) : ℝ :=
  if u ≤ 1 then (15 - 10*u + 3*u^2)/8 else u ^ (-(1/2 : ℝ))

def profile (u : ℝ) : ℝ :=
  if u ≤ 1 then (5 - 3*u)/2 else u ^ (-(3/2 : ℝ))

def slope (u : ℝ) : ℝ :=
  if u ≤ 1 then -(3/2) else -(3/2)*u ^ (-(5/2 : ℝ))

def F (x : Space) : ℝ := potential (‖x‖^2)
def P (x : Space) : Space := profile (‖x‖^2) • x
def g (x : Space) : ℝ := 15/2 * max (1 - ‖x‖^2) 0

private theorem glue {f a b c : ℝ → ℝ}
    (left : ∀ u ≤ 1, f u = a u) (right : ∀ u ≥ 1, f u = b u)
    (dl : ∀ u ≤ 1, HasDerivAt a (c u) u)
    (dr : ∀ u ≥ 1, HasDerivAt b (c u) u)
    (u : ℝ) : HasDerivAt f (c u) u := by
  rcases lt_trichotomy u 1 with h|h|h
  · exact (dl u h.le).congr_of_eventuallyEq
      ((gt_mem_nhds h : ∀ᶠ t in 𝓝 u, t < 1).mono fun t ht => left t ht.le)
  · subst u
    have l : HasDerivWithinAt f (c 1) (Iic 1) 1 :=
      (dl 1 le_rfl).hasDerivWithinAt.congr left (left 1 le_rfl)
    have r : HasDerivWithinAt f (c 1) (Ici 1) 1 :=
      (dr 1 le_rfl).hasDerivWithinAt.congr right (right 1 le_rfl)
    simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using l.union r
  · exact (dr u h.le).congr_of_eventuallyEq
      ((lt_mem_nhds h : ∀ᶠ t in 𝓝 u, 1 < t).mono fun t ht => right t ht.le)

private theorem profile_right (u : ℝ) (hu : 1 ≤ u) : profile u = u ^ (-(3/2 : ℝ)) := by
  rcases hu.eq_or_lt with e|e
  · subst u; norm_num [profile]
  · rw [profile,ite_eq_right e.not_ge]

private theorem slope_right (u : ℝ) (hu : 1 ≤ u) : slope u = -(3/2)*u ^ (-(5/2 : ℝ)) := by
  rcases hu.eq_or_lt with e|e
  · subst u; norm_num [slope]
  · rw [slope,ite_eq_right e.not_ge]

private theorem potential_right (u : ℝ) (hu : 1 ≤ u) : potential u = u ^ (-(1/2 : ℝ)) := by
  rcases hu.eq_or_lt with e|e
  · subst u; norm_num [potential]
  · rw [potential,ite_eq_right e.not_ge]

theorem dprofile (u : ℝ) : HasDerivAt profile (slope u) u := by
  refine glue (a := fun t => (5-3*t)/2) (fun t ht => ite_eq_left ht) profile_right ?_ ?_ u
  · intro t ht
    rw [slope,ite_eq_left ht]
    convert (((hasDerivAt_id' t).const_mul 3).const_sub 5).div_const 2 using 1
    norm_num
  · intro t ht
    rw [slope_right t ht]
    convert (hasDerivAt_id' t).rpow_const (p := -(3/2 : ℝ))
      (Or.inl (show t ≠ 0 by linarith)) using 1
    norm_num

theorem dpotential (u : ℝ) : HasDerivAt potential (-profile u / 2) u := by
  refine glue (a := fun t => (15-10*t+3*t^2)/8) (c := fun t => -profile t / 2)
    (fun t ht => ite_eq_left ht) potential_right ?_ ?_ u
  · intro t ht
    rw [profile,ite_eq_left ht]
    convert ((((hasDerivAt_id' t).const_mul 10).const_sub 15).add
      (((hasDerivAt_id' t).pow 2).const_mul 3)).div_const 8 using 1
    ring
  · intro t ht
    rw [profile_right t ht]
    convert (hasDerivAt_id' t).rpow_const (p := -(1/2 : ℝ))
      (Or.inl (show t ≠ 0 by linarith)) using 1
    norm_num
    ring


theorem regular_profile : ContDiff ℝ 1 profile := by
  have l : ContinuousOn slope (Iic 1) :=
    (continuousOn_const (c := -(3/2 : ℝ))).congr fun _ hu => ite_eq_left hu
  have r : ContinuousOn slope (Ici 1) := by
    apply ContinuousOn.congr _ (show EqOn slope _ (Ici 1) from fun u hu => slope_right u hu)
    exact continuousOn_const.mul (continuousOn_id.rpow_const (fun x hx =>
      Or.inl (show x ≠ 0 by have := mem_Ici.mp hx; linarith)))
  have cs : Continuous slope := by
    simpa only [Iic_union_Ici,continuousOn_univ] using
      l.union_of_isClosed r isClosed_Iic isClosed_Ici
  apply (contDiff_succ_iff_deriv (n := 0)).mpr
  refine ⟨fun x => (dprofile x).differentiableAt, by simp, ?_⟩
  rw [show deriv profile = slope from funext fun x => (dprofile x).deriv]
  exact contDiff_zero.mpr cs

theorem regular_potential : ContDiff ℝ 2 potential := by
  apply (contDiff_succ_iff_deriv (n := 1)).mpr
  refine ⟨fun x => (dpotential x).differentiableAt, by simp, ?_⟩
  rw [show deriv potential = (fun x => -profile x / 2) from funext fun x => (dpotential x).deriv]
  exact regular_profile.neg.div_const 2

theorem regular : ContDiff ℝ 2 F :=
  regular_potential.comp (by simp only [← real_inner_self_eq_norm_sq]; exact contDiff_id.inner ℝ contDiff_id : ContDiff ℝ _ (fun x : Space => ‖x‖^2))

theorem regular_P : ContDiff ℝ 1 P :=
  (regular_profile.comp (by simp only [← real_inner_self_eq_norm_sq]; exact contDiff_id.inner ℝ contDiff_id : ContDiff ℝ _ (fun x : Space => ‖x‖^2))).smul contDiff_id

theorem grad (x : Space) : gradient F x = -P x := by
  suffices h : HasGradientAt F (-P x) x from h.gradient
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert (dpotential (‖x‖^2)).comp_hasFDerivAt x (hasFDerivAt_id (𝕜 := ℝ) x).norm_sq using 1
  · rfl
  ext v
  simp [P]
  ring

theorem outside {x : Space} (hx : 1 ≤ ‖x‖) : F x = 1 / ‖x‖ := by
  rw [F,potential_right _ (by nlinarith),Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow,Real.sqrt_sq (norm_nonneg x),one_div]

theorem outside_P {x : Space} (hx : 1 ≤ ‖x‖) : P x = inverseCube x := by
  rw [P,inverseCube,profile_right _ (by nlinarith),Real.rpow_neg (by positivity),
    show (3/2 : ℝ) = (1/2 : ℝ) * ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_mul_natCast (by positivity),← Real.sqrt_eq_rpow,Real.sqrt_sq (norm_nonneg x)]

theorem continuous_g : Continuous g := by unfold g; fun_prop

theorem nonneg (x : Space) : 0 ≤ g x := mul_nonneg (by norm_num) (le_max_right _ _)

theorem positive : 0 < g 0 := by norm_num [g]

theorem outside_g {x : Space} (hx : 1 ≤ ‖x‖) : g x = 0 := by
  rw [g,max_eq_right (by nlinarith),mul_zero]

theorem compact_g : HasCompactSupport g := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) 1)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt (fun h => hx (outside_g h.le))

theorem div (x : Space) : fieldDiv P x = g x := by
  have h := (dprofile (‖x‖^2)).comp_hasFDerivAt x (hasFDerivAt_id (𝕜 := ℝ) x).norm_sq
  have e : fieldDiv (id : Space → Space) x = 3 := by
    simp [fieldDiv,divOp,coordVec]
  change fieldDiv (fun y => (profile ∘ fun z : Space => ‖id z‖^2) y • id y) x = _
  erw [fieldDiv_smul h.differentiableAt differentiableAt_id,e,along,h.fderiv]
  simp only [smul_apply,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,innerSL_apply_apply,id_eq,real_inner_self_eq_norm_sq,
    Function.comp_apply,smul_eq_mul,two_nsmul]
  by_cases hx : ‖x‖^2 ≤ 1
  · rw [g,max_eq_left (by linarith),profile,slope,ite_eq_left hx,ite_eq_left hx]
    ring
  · have hu := le_of_not_ge hx
    have ne : 0 < ‖x‖^2 := by linarith
    rw [outside_g (by nlinarith [norm_nonneg x]),profile_right _ hu,slope_right _ hu,
      show -(3/2 : ℝ) = -(5/2 : ℝ)+1 by norm_num,Real.rpow_add ne,Real.rpow_one]
    ring

end PlasmaLean.Circular.CoilControl.Newtonian
