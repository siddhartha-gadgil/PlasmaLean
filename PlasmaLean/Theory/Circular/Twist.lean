/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

/-! # Twist of the inverse area law at a nondegenerate centre

After the geometric reduction, the genuine area function has a fifth-order
remainder in the square root of energy. Differentiating requires two
derivatives of the remainder. We assume those via local C² regularity.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Twist
open Real Set Filter Topology

/-- Area divided by 2π, expressed as a function of the energy offset. -/
def area (ν c : ℝ) (G : ℝ → ℝ) (e : ℝ) : ℝ :=
  e / ν - c * e^2 / ν^3 + (√e)^5 * G (√e)

/-- Continuous extension of the derivative from positive offsets. -/
def slope (ν c : ℝ) (G : ℝ → ℝ) (e : ℝ) : ℝ :=
  1 / ν - 2*c*e/ν^3 + 5/2 * (√e)^3 * G (√e) + 1/2 * (√e)^4 * deriv G (√e)

/-- Continuous extension of the second derivative from positive offsets. -/
def bend (ν c : ℝ) (G : ℝ → ℝ) (e : ℝ) : ℝ :=
  -2*c/ν^3 + 15/4 * (√e) * G (√e) + 9/4 * (√e)^2 * deriv G (√e)
    + 1/4 * (√e)^3 * deriv (deriv G) (√e)

/-- The inverse second derivative, evaluated at the area of a given energy level. -/
def twist (ν c : ℝ) (G : ℝ → ℝ) (e : ℝ) : ℝ :=
  -bend ν c G e / (slope ν c G e)^3

variable {ν c e : ℝ} {G : ℝ → ℝ}

/-- First derivative identity away from the centre. -/
theorem area_deriv (c : ℝ) (hν : 0 < ν) (he : 0 < e) (hg : DifferentiableAt ℝ G (√e)) :
    HasDerivAt (area ν c G) (slope ν c G e) e := by
  have h := hasDerivAt_id' e
  have s := Real.hasDerivAt_sqrt he.ne'
  have p := Real.sqrt_pos_of_pos he
  have d := ((h.div_const ν).sub (((h.pow 2).const_mul c).div_const (ν^3))).add
    ((s.pow 5).mul (hg.hasDerivAt.comp e s))
  convert d using 1
  · rfl
  unfold slope
  norm_num
  field_simp
  ring

/-- Second derivative identity on a punctured interval. -/
theorem slope_deriv (c : ℝ) (hν : 0 < ν) (he : 0 < e)
    (hg : DifferentiableAt ℝ G (√e)) (hg' : DifferentiableAt ℝ (deriv G) (√e)) :
    HasDerivAt (slope ν c G) (bend ν c G e) e := by
  have h := hasDerivAt_id' e
  have s := Real.hasDerivAt_sqrt he.ne'
  have p := Real.sqrt_pos_of_pos he
  have d := (((hasDerivAt_const e (1/ν)).sub ((h.const_mul (2*c)).div_const (ν^3))).add
    (((s.pow 3).const_mul (5/2)).mul (hg.hasDerivAt.comp e s))).add
    (((s.pow 4).const_mul (1/2)).mul (hg'.hasDerivAt.comp e s))
  convert d using 1
  · rfl
  unfold bend
  norm_num
  field_simp
  ring

private theorem regular (hG : ContDiffAt ℝ 2 G 0) :
    ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ G (√t) ∧ DifferentiableAt ℝ (deriv G) (√t) := by
  have h : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by
    simpa using (continuous_sqrt.tendsto (0:ℝ))
  filter_upwards [h.eventually (hG.eventually (by norm_num))] with t ht
  exact ⟨ht.differentiableAt (by norm_num),
    (ht.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)⟩

private theorem slope_zero (ν c : ℝ) (G : ℝ → ℝ) : slope ν c G 0 = 1/ν := by simp [slope]

private theorem slope_cont (ν c : ℝ) (hG : ContDiffAt ℝ 2 G 0) :
    ContinuousAt (slope ν c G) 0 := by
  have h₁ : ContinuousAt G (√0) := by simpa using hG.continuousAt
  have h₂ : ContinuousAt (deriv G) (√0) := by
    simpa using (hG.derivWithin (m := 1) (by norm_num)).continuousAt
  unfold slope
  fun_prop

/-- The inverse-curvature expression approaches twice the quartic coefficient. -/
theorem twist_limit (c : ℝ) (hν : 0 < ν) (hG : ContDiffAt ℝ 2 G 0) :
    Tendsto (twist ν c G) (𝓝[>] 0) (𝓝 (2*c)) := by
  have h₁ : ContinuousAt G (√0) := by simpa using hG.continuousAt
  have h₂ : ContinuousAt (deriv G) (√0) := by
    simpa using (hG.derivWithin (m := 1) (by norm_num)).continuousAt
  have h₃ : ContinuousAt (deriv (deriv G)) (√0) := by
    simpa using ((hG.derivWithin (m := 1) (by norm_num)).derivWithin
      (m := 0) (by norm_num)).continuousAt
  have hb : ContinuousAt (bend ν c G) 0 := by unfold bend; fun_prop
  have h : ContinuousAt (twist ν c G) 0 :=
    hb.neg.div ((slope_cont ν c hG).pow 3) (by rw [slope_zero]; positivity)
  have heq : twist ν c G 0 = 2*c := by
    simp [twist, bend, slope_zero]
    field_simp
  rw [← heq]
  exact h.continuousWithinAt

private theorem inv_formula {f g F : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivAt f a e) (hdf : HasDerivAt F b e)
    (h : ∀ᶠ x in 𝓝 e, HasDerivAt f (F x) x)
    (hg : ContDiffAt ℝ 2 g (f e)) (inv : g ∘ f =ᶠ[𝓝 e] id) :
    deriv (deriv g) (f e) = -b / a^3 := by
  have h₁ := hg.differentiableAt (by norm_num)
  have h₂ := (hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hprod : deriv g (f e) * a = 1 :=
    ((h₁.hasDerivAt.comp e hf).congr_of_eventuallyEq inv.symm).unique (hasDerivAt_id e)
  have heq : (fun x => deriv g (f x) * F x) =ᶠ[𝓝 e] fun _ => 1 := by
    filter_upwards [h,hf.continuousAt.eventually (hg.eventually (by norm_num)),
      inv.eventuallyEq_nhds] with x hx gx hix
    exact (((gx.differentiableAt (by norm_num)).hasDerivAt.comp x hx).congr_of_eventuallyEq
      hix.symm).unique (hasDerivAt_id x)
  have hd := (((h₂.hasDerivAt.comp e hf).mul hdf).congr_of_eventuallyEq
    (show (fun _ => (1:ℝ)) =ᶠ[𝓝 e] (deriv g ∘ f) * F from heq.symm)).unique
      (hasDerivAt_const e (1:ℝ))
  rw [show F e = a from h.self_of_nhds.unique hf, Function.comp_apply] at hd
  have ha : a ≠ 0 := by intro h0; simp [h0] at hprod
  apply (eq_div_iff (pow_ne_zero 3 ha)).mpr
  linear_combination a * hd - b * hprod

/-- For any local C² inverse on positive energies, the actual second derivative
of that inverse, evaluated at the corresponding areas, tends to 2c. -/
theorem inverse_limit {g : ℝ → ℝ} (hν : 0 < ν) (hG : ContDiffAt ℝ 2 G 0)
    (hg : ∀ᶠ e in 𝓝[>] 0, ContDiffAt ℝ 2 g (area ν c G e))
    (inv : g ∘ area ν c G =ᶠ[𝓝[>] 0] id) :
    Tendsto (fun e => deriv (deriv g) (area ν c G e)) (𝓝[>] 0) (𝓝 (2*c)) := by
  apply (twist_limit c hν hG).congr'
  have he : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  have lift {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝[>] (0:ℝ), p x) :
      ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ᶠ y in 𝓝 x, p y := by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [(eventually_nhdsWithin_iff.mp h).eventually_nhds] with x hx hpx
    filter_upwards [hx, Ioi_mem_nhds hpx] with y hy hpy
    exact hy hpy
  have hr := (regular hG).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [he,hr,hg,lift hr,lift inv] with e hpos hr' hge hreg hi
  apply Eq.symm
  refine inv_formula (area_deriv c hν hpos hr'.1)
    (slope_deriv c hν hpos hr'.1 hr'.2) ?_ hge hi
  filter_upwards [hreg, Ioi_mem_nhds hpos] with x hx hp
  exact area_deriv c hν hp hx.1

/-- A nonzero coefficient supplies a strict twist margin on a
nondegenerate compact interval of positive energies. -/
theorem annulus {g : ℝ → ℝ} (hν : 0 < ν) (hc : c ≠ 0) (hG : ContDiffAt ℝ 2 G 0)
    (hg : ∀ᶠ e in 𝓝[>] 0, ContDiffAt ℝ 2 g (area ν c G e))
    (inv : g ∘ area ν c G =ᶠ[𝓝[>] 0] id) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      ∀ e ∈ Icc a b, |c| < |deriv (deriv g) (area ν c G e)| := by
  have h : |c| < |2*c| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_pos.mpr hc]
  have he := (inverse_limit hν hG hg inv).abs.eventually (lt_mem_nhds h)
  obtain ⟨r, hr, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  change 0 < r at hr
  refine ⟨r/3,r/2,by linarith,by linarith,?_⟩
  intro e he
  exact hs (show e ∈ Ioo 0 r from ⟨by linarith [he.1], by linarith [he.2]⟩)

/-- The area itself supplies a C² local inverse for all small positive levels. -/
theorem local_inverse (c : ℝ) (hν : 0 < ν) (hG : ContDiffAt ℝ 2 G 0) :
    ∃ g : ℝ → ℝ, (∀ᶠ e in 𝓝[>] 0, ContDiffAt ℝ 2 g (area ν c G e)) ∧
      g ∘ area ν c G =ᶠ[𝓝[>] 0] id := by
  have h : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by
    simpa using (continuous_sqrt.tendsto (0:ℝ))
  have hs := (slope_cont ν c hG).eventually
    (lt_mem_nhds (show 0 < slope ν c G 0 by rw [slope_zero]; positivity))
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), ContDiffAt ℝ 2 (area ν c G) t ∧
      0 < deriv (area ν c G) t := by
    have lift := (h.eventually (hG.eventually (by norm_num))).and hs
    filter_upwards [self_mem_nhdsWithin,lift.filter_mono nhdsWithin_le_nhds]
      with t ht htg
    have hp : 0 < t := ht
    constructor
    · have hc : ContDiffAt ℝ 2 G (√t) := htg.1
      have hn := hp.ne'
      unfold area
      fun_prop
    · rw [(area_deriv c hν hp (htg.1.differentiableAt (by norm_num))).deriv]
      exact htg.2
  obtain ⟨r,hr,hsr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  have hm : StrictMonoOn (area ν c G) (Ioo 0 r) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 r) ?_ ?_
    · exact fun t ht => (hsr ht).1.continuousAt.continuousWithinAt
    · exact fun t ht => (hsr (interior_subset ht)).2
  let g := Function.invFunOn (area ν c G) (Ioo 0 r)
  have gi : ∀ t ∈ Ioo 0 r, g (area ν c G t) = t := fun _ ht =>
    hm.injOn.leftInvOn_invFunOn ht
  refine ⟨g, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    have hf := (hsr ht).1
    have hd := (hf.differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt_equiv
      (hsr ht).2.ne'
    have gi' : ∀ᶠ s in 𝓝 t, g (area ν c G s) = s :=
      (isOpen_Ioo.eventually_mem ht).mono gi
    apply (hf.to_localInverse hd (by norm_num)).congr_of_eventuallyEq
    exact (hf.hasStrictFDerivAt hd (by norm_num)).localInverse_unique gi'
  · exact (eventually_mem_set.mpr (Ioo_mem_nhdsGT hr)).mono gi

/-- A nonzero quartic coefficient forces a nondegenerate band with a
uniform twist margin. The local inverse comes from the area function. -/
theorem exists_twist_band (hν : 0 < ν) (hc : c ≠ 0) (hG : ContDiffAt ℝ 2 G 0) :
    ∃ (g : ℝ → ℝ) (a b : ℝ), 0 < a ∧ a < b ∧
      ∀ e ∈ Icc a b, g (area ν c G e) = e ∧ ContDiffAt ℝ 2 g (area ν c G e) ∧
        0 < deriv (area ν c G) e ∧ |c| < |deriv (deriv g) (area ν c G e)| := by
  obtain ⟨g,hg,hi⟩ := local_inverse c hν hG
  have h : |c| < |2*c| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_pos.mpr hc]
  have hp := (slope_cont ν c hG).eventually
    (lt_mem_nhds (show 0 < slope ν c G 0 by rw [slope_zero]; positivity))
  have he := (inverse_limit hν hG hg hi).abs.eventually (lt_mem_nhds h)
  have all : ∀ᶠ e in 𝓝[>] (0:ℝ), g (area ν c G e) = e ∧
      ContDiffAt ℝ 2 g (area ν c G e) ∧ 0 < deriv (area ν c G) e ∧
      |c| < |deriv (deriv g) (area ν c G e)| := by
    filter_upwards [hi,hg,he,self_mem_nhdsWithin,
      (hp.and (regular hG)).filter_mono nhdsWithin_le_nhds] with t gi gc hm ht hs
    exact ⟨gi, gc, (area_deriv c hν ht hs.2.1).deriv.symm ▸ hs.1, hm⟩
  obtain ⟨r, hr, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp all
  change 0 < r at hr
  refine ⟨g,r/3,r/2,by linarith,by linarith,?_⟩
  intro e he
  exact hs (show e ∈ Ioo 0 r from ⟨by linarith [he.1], by linarith [he.2]⟩)

end PlasmaLean.Circular.Twist
