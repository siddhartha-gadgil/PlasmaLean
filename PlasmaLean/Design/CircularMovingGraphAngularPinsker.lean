/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAngularStep
public import PlasmaLean.Design.CircularMovingGraphEntropyFlux
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Sharp first-moment Pinsker estimate for density pairs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open Fields MeasureTheory Filter Topology
open scoped RealInnerProductSpace


private def remKL (x : ℝ) := x * Real.log x - x + 1 - 3/2 * (x-4+9/(x+2))
private def slopeKL (x : ℝ) := Real.log x - 3/2 * (1-9/(x+2)^2)

private theorem remD (x : ℝ) (px : 0 < x) : HasDerivAt remKL (slopeKL x) x := by
  have h := hasDerivAt_id' x
  have m := ((h.mul (Real.hasDerivAt_log px.ne')).sub h).add_const (1:ℝ)
  have r := (h.sub_const 4).add ((hasDerivAt_const x (9:ℝ)).div
    (h.add_const 2) (by dsimp; positivity))
  convert m.sub (r.const_mul (3/2 : ℝ)) using 1
  · rfl
  unfold slopeKL
  field_simp
  ring

private theorem slopeD (x : ℝ) (px : 0 < x) :
    HasDerivAt (deriv remKL) ((x-1)^2*(x+8)/(x*(x+2)^3)) x := by
  have h := hasDerivAt_id' x
  have r := (hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_const x (9:ℝ)).div
    ((h.add_const 2).pow 2) (by dsimp; positivity))
  have e : deriv remKL =ᶠ[𝓝 x] slopeKL := by
    filter_upwards [lt_mem_nhds px] with y py using (remD y py).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ e
  convert (Real.hasDerivAt_log px.ne').sub (r.const_mul (3/2 : ℝ)) using 1
  · rfl
  dsimp
  field_simp
  ring

private theorem rem_pos (x : ℝ) (px : 0 < x) : 0 ≤ remKL x := by
  have op := (isOpen_Ioi (a := (0:ℝ))).interior_eq
  have cv : ConvexOn ℝ (Set.Ioi 0) remKL := by
    apply convexOn_of_deriv2_nonneg (convex_Ioi _)
    · exact fun y py => (remD y py).continuousAt.continuousWithinAt
    · rw [op]; exact fun y py => (remD y py).differentiableAt.differentiableWithinAt
    · rw [op]; exact fun y py => (slopeD y py).differentiableAt.differentiableWithinAt
    rw [op]
    intro y py
    change 0 < y at py
    change 0 ≤ deriv (deriv remKL) y
    rw [(slopeD y py).deriv]
    positivity
  have h : HasDerivAt remKL 0 1 := by
    convert remD 1 one_pos using 1
    norm_num [slopeKL]
  have z : remKL 1 = 0 := by norm_num [remKL]
  rcases lt_trichotomy x 1 with lt|eq|gt
  · have b := cv.slope_le_of_hasDerivAt px one_pos lt h
    rw [slope_def_field,z,div_le_iff₀ (sub_pos.mpr lt)] at b
    linarith
  · rw [eq,z]
  have b := cv.le_slope_of_hasDerivAt one_pos px gt h
  rw [slope_def_field,z,le_div_iff₀ (sub_pos.mpr gt)] at b
  linarith

private theorem scalar_KL {x y : ℝ} (px : 0 ≤ x) (py : 0 < y) :
    3*(x-y)^2 ≤ 2*(x+2*y)*entropy x y := by
  rcases px.eq_or_lt with e|p
  · subst x
    simp [entropy]
    nlinarith [sq_nonneg y]
  have h := rem_pos (x/y) (by positivity)
  unfold remKL at h
  have e : x/y-4+9/(x/y+2) = (x-y)^2/(y*(x+2*y)) := by
    field_simp
    ring
  rw [e, sub_nonneg,← mul_div_assoc, div_le_iff₀ (by positivity)] at h
  unfold entropy
  field_simp at h
  linarith

private theorem pinsker_linear {x y : ℝ} (px : 0 ≤ x) (py : 0 < y) (t : ℝ) :
    2*t*|x-y| ≤ t^2/3*(x+2*y) + 2*entropy x y := by
  have h := sq_nonneg (t*(x+2*y) - 3*|x-y|)
  rw [sub_sq, mul_pow 3, sq_abs] at h
  apply le_of_mul_le_mul_left _ (show 0 < x+2*y by positivity)
  linarith [scalar_KL px py]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Equal mass Pinsker bound for the first moments of densities on the unit ball. -/
theorem angular_pinsker {f g : Ω → ℝ} {v : Ω → Space}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hv : AEStronglyMeasurable v μ) (bv : ∀ x, ‖v x‖ ≤ 1)
    (pf : ∀ x, 0 ≤ f x) (pg : ∀ x, 0 ≤ g x) (ac : ∀ x, g x = 0 → f x = 0)
    (mass : ∫ x, f x ∂μ = ∫ x, g x ∂μ)
    (pm : 0 < ∫ x, g x ∂μ)
    (hk : Integrable (fun x => entropy (f x) (g x)) μ) :
    ‖(∫ x, f x • v x ∂μ) - ∫ x, g x • v x ∂μ‖^2 ≤
      2*(∫ x, g x ∂μ)*(∫ x, entropy (f x) (g x) ∂μ) := by
  have hi (a : Ω → ℝ) (ha : Integrable a μ) :
      Integrable (fun x => a x • v x) μ :=
    ha.norm.mono' (ha.aestronglyMeasurable.smul hv) (ae_of_all _ fun x => by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (bv x))
  let w := fun x => |f x-g x|
  have iw : Integrable w μ := (hf.sub hg).abs
  have b : ‖(∫ x, f x • v x ∂μ) - ∫ x, g x • v x ∂μ‖ ≤ ∫ x, w x ∂μ := by
    rw [← integral_sub (hi f hf) (hi g hg)]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono ((hi f hf).sub (hi g hg)).norm iw
    intro x
    simp only [Pi.sub_apply,← sub_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (bv x)
  let t := (∫ x, w x ∂μ)/(∫ x, g x ∂μ)
  have h : (∫ x, 2*t*w x ∂μ) ≤
      ∫ x, t^2/3*(f x+2*g x) + 2*entropy (f x) (g x) ∂μ := by
    apply integral_mono (iw.const_mul _) (((hf.add (hg.const_mul 2)).const_mul _).add
      (hk.const_mul 2))
    intro x
    rcases (pg x).eq_or_lt with e|p
    · simp [w,ac x e.symm,e.symm,entropy]
    exact pinsker_linear (pf x) p t
  have hs : Integrable (fun x => f x + 2*g x) μ := hf.add (hg.const_mul 2)
  rw [integral_add (hs.const_mul (t^2/3)) (hk.const_mul 2),
    integral_const_mul, integral_const_mul,integral_const_mul,
    integral_add hf (hg.const_mul 2),integral_const_mul,mass] at h
  apply (pow_le_pow_left₀ (norm_nonneg _) b 2).trans
  unfold t at h
  field_simp at h
  linarith

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
