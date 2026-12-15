/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Analytic Morse coordinate at a nondegenerate maximum (Q-37(b), claim 36, N-220)

Source: "Proofs for PlasmaLean" (15 December 2026), Q-37(b), p. 19: "At a maximum use an
analytic increasing coordinate `x` with `b = c − x²`".

* `exists_analytic_inverse`: the analytic inverse function theorem in one real variable, with
  both one-sided inverse identities and the derivative.
* `exists_analytic_sqrt`: an analytic square root near a positive value.
* `quadratic_factor`: at a nondegenerate maximum, `b(x) − b(s) = (s − x)² φ(s)` with `φ`
  analytic and `φ(x) > 0`; `strict_max`: `b < b(x)` on a punctured neighbourhood.
* `morse_coordinate`: **an analytic `g` with `g(0) = x`, `g'(0) > 0` and `b(g(u)) = b(x) − u²`
  near `0`.**
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace PlasmaLean.Kinetic.MorseCoordinate

/-- Analytic inverse function theorem in one real variable. -/
theorem exists_analytic_inverse {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x)
    (hd : deriv f x ≠ 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g (f x) ∧ g (f x) = x ∧ (∀ᶠ y in 𝓝 (f x), f (g y) = y) ∧
      (∀ᶠ s in 𝓝 x, g (f s) = s) ∧ HasDerivAt g (deriv f x)⁻¹ (f x) :=
  ⟨_, hf.analyticAt_localInverse hd,
    (hf.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds,
    hf.hasStrictDerivAt.eventually_right_inverse hd,
    hf.hasStrictDerivAt.eventually_left_inverse hd,
    (hf.hasStrictDerivAt.to_localInverse hd).hasDerivAt⟩

/-- An analytic square root near a positive value. -/
theorem exists_analytic_sqrt {v : ℝ} (hv : 0 < v) :
    ∃ r : ℝ → ℝ, AnalyticAt ℝ r v ∧ 0 < r v ∧ ∀ᶠ y in 𝓝 v, r y ^ 2 = y := by
  have ha : 0 < √v := Real.sqrt_pos.mpr hv
  have hf : AnalyticAt ℝ (fun y : ℝ => y ^ 2) √v := by fun_prop
  have hd : deriv (fun y : ℝ => y ^ 2) √v ≠ 0 := by
    rw [(hasDerivAt_pow 2 √v).deriv]; positivity
  obtain ⟨r, hra, hr0, hrr, -, -⟩ := exists_analytic_inverse hf hd
  have hv' : √v ^ 2 = v := Real.sq_sqrt hv.le
  rw [hv'] at hra hr0 hrr
  exact ⟨r, hra, hr0 ▸ ha, hrr⟩

/-- **Quadratic factorization** at a nondegenerate maximum. -/
theorem quadratic_factor {b : ℝ → ℝ} {x : ℝ} (hb : AnalyticAt ℝ b x) (h1 : deriv b x = 0)
    (h2 : deriv (deriv b) x < 0) :
    ∃ φ : ℝ → ℝ, AnalyticAt ℝ φ x ∧ 0 < φ x ∧ ∀ s, b x - b s = (s - x) ^ 2 * φ s := by
  set f : ℝ → ℝ := fun s => b x - b s with hf
  have hfa : AnalyticAt ℝ f x := analyticAt_const.sub hb
  have hdf : ∀ s, deriv f s = -deriv b s := fun s => by
    simp only [hf]; exact deriv_const_sub _
  set φ₁ := dslope f x with hφ₁
  set φ := dslope φ₁ x with hφ
  have hφ₁a : AnalyticAt ℝ φ₁ x := hfa.dslope x
  have hφa : AnalyticAt ℝ φ x := hφ₁a.dslope x
  have hf1 : ∀ s, f s = (s - x) * φ₁ s := fun s => by
    have := sub_smul_dslope f x s
    simp only [smul_eq_mul, hf, sub_self, sub_zero] at this
    simp only [hf, hφ₁]; linarith
  have hφ₁x : φ₁ x = 0 := by rw [hφ₁, dslope_same, hdf, h1, neg_zero]
  have hf2 : ∀ s, φ₁ s = (s - x) * φ s := fun s => by
    have := sub_smul_dslope φ₁ x s
    rw [hφ₁x, sub_zero, smul_eq_mul] at this
    rw [hφ]; linarith
  refine ⟨φ, hφa, ?_, fun s => ?_⟩
  · -- `φ x = φ₁'(x) = −b''(x)/2`
    have hD : deriv f =ᶠ[𝓝 x] fun s => φ₁ s + (s - x) * deriv φ₁ s := by
      filter_upwards [hφ₁a.eventually_analyticAt] with s hs
      have hfun : f = fun s => (s - x) * φ₁ s := funext hf1
      rw [hfun]
      have := ((hasDerivAt_id' (x := s)).sub_const x).fun_mul hs.differentiableAt.hasDerivAt
      rw [this.deriv]; simp
    have hDD : HasDerivAt (fun s => φ₁ s + (s - x) * deriv φ₁ s)
        (deriv φ₁ x + (1 * deriv φ₁ x + (x - x) * deriv (deriv φ₁) x)) x :=
      hφ₁a.differentiableAt.hasDerivAt.add (((hasDerivAt_id' (x := x)).sub_const x).fun_mul
        hφ₁a.deriv.differentiableAt.hasDerivAt)
    have h3 : deriv (deriv f) x = 2 * deriv φ₁ x := by
      rw [hD.deriv_eq, hDD.deriv]; ring
    have h4 : deriv (deriv f) x = -deriv (deriv b) x := by
      have : deriv f = fun s => -deriv b s := funext hdf
      rw [this, deriv.fun_neg]
    have h5 : φ x = deriv φ₁ x := by rw [hφ, dslope_same]
    rw [h5]; linarith
  · have := hf1 s
    rw [hf2 s] at this
    simp only [hf] at this
    rw [this]; ring

/-- A nondegenerate maximum is strict. -/
theorem strict_max {b : ℝ → ℝ} {x : ℝ} (hb : AnalyticAt ℝ b x) (h1 : deriv b x = 0)
    (h2 : deriv (deriv b) x < 0) : ∀ᶠ s in 𝓝[≠] x, b s < b x := by
  obtain ⟨φ, hφa, hφ0, hφ⟩ := quadratic_factor hb h1 h2
  have hpos : ∀ᶠ s in 𝓝 x, 0 < φ s := hφa.continuousAt.eventually (lt_mem_nhds hφ0)
  filter_upwards [hpos.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs (hsx : s ≠ x)
  have := hφ s
  have : 0 < (s - x) ^ 2 * φ s := mul_pos (by positivity [sub_ne_zero.mpr hsx]) hs
  linarith

/-- **The analytic Morse coordinate.** -/
theorem morse_coordinate {b : ℝ → ℝ} {x : ℝ} (hb : AnalyticAt ℝ b x) (h1 : deriv b x = 0)
    (h2 : deriv (deriv b) x < 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = x ∧ 0 < deriv g 0 ∧
      ∀ᶠ u in 𝓝 0, b (g u) = b x - u ^ 2 := by
  obtain ⟨φ, hφa, hφ0, hφ⟩ := quadratic_factor hb h1 h2
  obtain ⟨r, hra, hr0, hrr⟩ := exists_analytic_sqrt hφ0
  set ψ : ℝ → ℝ := fun s => (s - x) * r (φ s) with hψ
  have hrφ : AnalyticAt ℝ (fun s => r (φ s)) x := hra.comp hφa
  have hψa : AnalyticAt ℝ ψ x := (analyticAt_id.sub analyticAt_const).mul hrφ
  have hψd : HasDerivAt ψ (r (φ x)) x := by
    have := ((hasDerivAt_id' (x := x)).sub_const x).fun_mul hrφ.differentiableAt.hasDerivAt
    simpa using this
  have hψx : ψ x = 0 := by simp [hψ]
  obtain ⟨g, hga, hgx, hgr, -, hgd⟩ := exists_analytic_inverse hψa (by rw [hψd.deriv]; positivity)
  rw [hψx] at hga hgx hgr hgd
  refine ⟨g, hga, hgx, ?_, ?_⟩
  · rw [hgd.deriv, hψd.deriv]; positivity
  · have hsq : ∀ᶠ s in 𝓝 x, r (φ s) ^ 2 = φ s := hφa.continuousAt.tendsto.eventually hrr
    have hg_t : Tendsto g (𝓝 0) (𝓝 x) := hgx ▸ hga.continuousAt.tendsto
    filter_upwards [hgr, hg_t.eventually hsq] with u hu1 hu2
    have e := hφ (g u)
    have : ψ (g u) ^ 2 = (g u - x) ^ 2 * φ (g u) := by
      simp only [hψ]; rw [mul_pow, hu2]
    rw [hu1] at this
    linarith

end PlasmaLean.Kinetic.MorseCoordinate
