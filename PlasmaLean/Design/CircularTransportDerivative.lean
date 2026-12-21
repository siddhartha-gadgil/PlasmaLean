/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularModeCohomology

/-! # The first angular derivative of a strip function -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology

private theorem shift_derivative {f : Angles → ℂ} (p : Angles)
    (per : ∀ z, f (z+p) = f z) (z : Angles) :
    fderiv ℂ f (z+p) = fderiv ℂ f z := by
  rw [← fderiv_comp_add_right, funext per]

/-- On smaller strips the derivative has a Fourier expansion with just
one extra power of the mode length. -/
theorem strip_partial {s A B : ℝ} {f : Angles → ℂ} (h : StripFunction s A f)
    (bd : ∀ z ∈ strip s, ‖fderiv ℂ f z‖ ≤ B) :
    StripFunction s B (fun z => fderiv ℂ f z (1,0)) := by
  have unit : ‖((1,0) : Angles)‖ = 1 := by simp [Prod.norm_def]
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    have ha := (norm_nonneg _).trans (h.bound z hz)
    obtain ⟨r,lo,hi⟩ := exists_between (max_lt hz.1 hz.2)
    let σ := min 1 ((r - max |z.1.im| |z.2.im|)/2)
    have pos : 0 < σ := lt_min one_pos (half_pos (sub_pos.mpr lo))
    have le : σ ≤ 1 := min_le_left _ _
    have sub : max |z.1.im| |z.2.im| < r - σ := by
      have half : σ ≤ (r - max |z.1.im| |z.2.im|)/2 := min_le_right _ _
      linarith
    have mem : z ∈ strip (r-σ) := max_lt_iff.mp sub
    have sr : σ < r := by linarith [(abs_nonneg _).trans (le_max_left |z.1.im| |z.2.im|)]
    have dec := h.decay (pos.trans sr) hi
    let a (k : Mode) := coeff2 f k * phaseK k (1,0)
    have da : Decay a A r 1 := by
      intro k
      have b := (phaseK k).le_of_opNorm_le (phaseK_bound k) ((1,0) : Angles)
      rw [unit,mul_one] at b
      unfold a
      rw [norm_mul,pow_one]
      refine (mul_le_mul (dec k) b (norm_nonneg _) (by positivity)).trans ?_
      rw [pow_zero,mul_one,mul_right_comm]
    apply (da.diff ha pos le mem).differentiableAt.congr_of_eventuallyEq
    filter_upwards [(strip_open _).eventually_mem mem] with w hw
    have eq : series (coeff2 f) =ᶠ[𝓝 w] f := by
      filter_upwards [(strip_open _).eventually_mem hw] with q hq
      exact h.expand ha hi pos le sr q hq
    rw [← eq.fderiv_eq (𝕜 := ℂ),dec.apply ha pos le hw]
    unfold series
    exact tsum_congr fun k => mul_right_comm _ _ _
  · intro z hz
    simpa only [unit,mul_one] using (fderiv ℂ f z).le_of_opNorm_le (bd z hz) ((1,0) : Angles)
  · intro x y
    have p := shift_derivative (f := f) (2*Real.pi,0)
      (fun ⟨a,b⟩ => by simpa using h.pa a b) (x,y)
    simpa using congrArg (fun L : Angles →L[ℂ] ℂ => L (1,0)) p
  · intro x y
    have p := shift_derivative (f := f) (0,2*Real.pi)
      (fun ⟨a,b⟩ => by simpa using h.pu a b) (x,y)
    simpa using congrArg (fun L : Angles →L[ℂ] ℂ => L (1,0)) p

theorem partial_real {s A : ℝ} {f : Angles → ℂ} (hs : 0 < s) (h : StripFunction s A f)
    (real : ∀ x y : ℝ, (f (x,y)).im = 0) (x y : ℝ) :
    (fderiv ℂ f (x,y) (1,0)).im = 0 := by
  have df := (h.hol (x,y) (by simp [strip,hs])).hasFDerivAt.restrictScalars ℝ
  have line : HasDerivAt (fun t : ℝ => ((t:ℂ),(y:ℂ))) ((1,0) : Angles) x := by
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := x)).hasDerivAt.prodMk
      (hasDerivAt_const x (y:ℂ))
  have e := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (df.comp_hasDerivAt x line)
  exact e.unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => real t y))

end PlasmaLean.Circular.CoilControl.Newton
