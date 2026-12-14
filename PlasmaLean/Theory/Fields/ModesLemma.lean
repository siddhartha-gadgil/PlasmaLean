/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.PoleModesCore
public import TauCeti.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Lemma [modes] of the exterior-rigidity paper, in the form stated

For complex-valued functions on `ℝ³` the gradient is taken componentwise (`cgrad`, by partial
derivatives along the axes), and the rank form of a complex field `B` is extended
complex-bilinearly: `q = B · B`, `p = B · ∇q`, `w = B · ∇p`, `R(B) = ∇q · (∇p × ∇w)` (`crank`).

* `cgrad_of_eq`: off the origin, `∇(r^{−a} F) = r^{−a−2} (S ∇F − a F x)` for a complex
  polynomial `F` (`hgradR a F`);
* `crank_of_eq`: if `B = r^{−e} V` off the origin, `R(B) = r^{−9e−12} detV e V`;
* `poly_eq_zero_of_eval`: a complex polynomial vanishing on `ℝ³ ∖ {0}` is zero;
* `snd_eq_zero_of_rank`: the hypothesis of the lemma gives the polynomial identity of
  `modes_eq_one` (clear the radial factor `r^{−9e−12}`, take the `τ`-coefficient);
* **`modes_of_poleTest`**: with `Φ₀ = r^{−2ℓ−1} Ψ`, `Φ₁ = r^{−2ℓ−2j−1} η`, if
  `d/dτ|₀ R(∇(Φ₀ + τ Φ₁)) = 0` on `ℝ³ ∖ {0}`, then `j = k = 1` (from `modes_eq_one_of`);
  **`modes_int_of_poleTest`**: for any `k ∈ ℤ ∖ {0}`, `j = 1` and `k = ±1` (negative `k` by
  conjugation). The unconditional `modes`, `modes_int` are in `ExteriorRigidityFull`.
-/

open MvPolynomial Filter Topology
open scoped Polynomial

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.Modes

open PlasmaLean.Fields PlasmaLean.Fields.PoleJet
open PlasmaLean.Fields.NullCone (hgradR gradR qV pV wV detV)
open Matrix

/-! ## Complex calculus on `ℝ³` -/

/-- Evaluation of a complex polynomial at a real point. -/
def evalC (y : Space) : CP →+* ℂ := MvPolynomial.eval fun k => ((y k : ℝ) : ℂ)

/-- The unit vector `e_i`. -/
def ev (i : Fin 3) : Space := EuclideanSpace.single i 1

/-- The partial derivative `∂_i f (y)` of a complex function. -/
def pd (f : Space → ℂ) (y : Space) (i : Fin 3) : ℂ := deriv (fun t : ℝ => f (y + t • ev i)) 0

/-- The gradient `∇f = (∂₁f, ∂₂f, ∂₃f)` of a complex function. -/
def cgrad (f : Space → ℂ) (y : Space) : Fin 3 → ℂ := fun i => pd f y i

/-- `q = B · B` (complex bilinear). -/
def cq (B : Space → Fin 3 → ℂ) (y : Space) : ℂ := B y ⬝ᵥ B y

/-- `p = B · ∇q`. -/
def cp (B : Space → Fin 3 → ℂ) (y : Space) : ℂ := B y ⬝ᵥ cgrad (cq B) y

/-- `w = B · ∇p`. -/
def cw (B : Space → Fin 3 → ℂ) (y : Space) : ℂ := B y ⬝ᵥ cgrad (cp B) y

/-- **The rank form** `R(B) = ∇q · (∇p × ∇w)` of a complex field, complex bilinear. -/
def crank (B : Space → Fin 3 → ℂ) (y : Space) : ℂ :=
  cgrad (cq B) y ⬝ᵥ (cgrad (cp B) y ⨯₃ cgrad (cw B) y)

/-- `‖y‖^{−a}` as a complex number. -/
def nr (a : ℕ) (y : Space) : ℂ := ((‖y‖ ^ (-(a : ℝ)) : ℝ) : ℂ)

theorem nr_mul {y : Space} (hy : y ≠ 0) (a b : ℕ) : nr a y * nr b y = nr (a + b) y := by
  rw [nr, nr, nr, ← Complex.ofReal_mul, ← Real.rpow_add (norm_pos_iff.mpr hy)]
  push_cast; ring_nf

theorem nr_ne_zero {y : Space} (hy : y ≠ 0) (a : ℕ) : nr a y ≠ 0 := by
  rw [nr, Complex.ofReal_ne_zero]
  exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) _).ne'

theorem evalC_normSq (y : Space) : evalC y (normSq (Fin 3) ℂ) = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [evalC, normSq_def, Fin.sum_univ_three]

theorem line_apply (y : Space) (i k : Fin 3) (t : ℝ) :
    (y + t • ev i) k = y k + t * ev i k := by
  simp [ev]

theorem line_zero (y : Space) (i : Fin 3) : y + (0 : ℝ) • ev i = y := by simp

theorem hasDerivAt_evalC_line (F : CP) (y : Space) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => evalC (y + t • ev i) F) (evalC y (pderiv i F)) 0 := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa [evalC] using hasDerivAt_const (0 : ℝ) a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p k hp =>
    have hx : HasDerivAt (fun t : ℝ => (((y + t • ev i) k : ℝ) : ℂ)) ((ev i k : ℝ) : ℂ) 0 := by
      have : HasDerivAt (fun t : ℝ => (y + t • ev i) k) (ev i k) 0 := by
        simp only [line_apply]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ev i k)).const_add (y k)
      exact this.ofReal_comp
    have h := hp.mul hx
    simp only [line_zero] at h
    convert h using 1
    · funext t; simp [evalC]
    · simp only [evalC, map_mul, map_add, Derivation.leibniz, pderiv_X, smul_eq_mul, eval_X,
        ev, PiLp.single_apply, Pi.single_apply]
      by_cases hik : k = i
      · subst hik; simp; ring
      · simp [hik]; ring

theorem hasDerivAt_norm_line (a : ℕ) {y : Space} (hy : y ≠ 0) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => ‖y + t • ev i‖ ^ (-(a : ℝ)))
      (-(a : ℝ) * ‖y‖ ^ (-(a : ℝ) - 2) * y i) 0 := by
  have h1 := TauCeti.hasFDerivAt_norm_rpow_of_ne (-(a : ℝ)) hy
  have hl : HasDerivAt (fun t : ℝ => y + t • ev i) (ev i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ev i)).const_add y
  have h : HasDerivAt (fun t : ℝ => ‖y + t • ev i‖ ^ (-(a : ℝ))) _ 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 hl (line_zero y i).symm
  refine h.congr_deriv ?_
  simp [ev, EuclideanSpace.inner_single_right]

/-- **Partial derivatives of `r^{−a} F`**, `F` a complex polynomial, off the origin. -/
theorem hasDerivAt_line_normPow (a : ℕ) (F : CP) {y : Space} (hy : y ≠ 0) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => nr a (y + t • ev i) * evalC (y + t • ev i) F)
      (nr (a + 2) y * evalC y (hgradR a F i)) 0 := by
  have h := (hasDerivAt_norm_line a hy i).ofReal_comp.mul (hasDerivAt_evalC_line F y i)
  simp only [line_zero] at h
  refine h.congr_deriv ?_
  have hpos := norm_pos_iff.mpr hy
  have hpow : ‖y‖ ^ (-(a : ℝ)) = ‖y‖ ^ (-(a : ℝ) - 2) * ‖y‖ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hpos]; norm_num
  have hpow' : ‖y‖ ^ (-((a + 2 : ℕ) : ℝ)) = ‖y‖ ^ (-(a : ℝ) - 2) := by
    congr 1; push_cast; ring
  simp only [nr, hgradR, gradR, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul,
    evalC_normSq, map_natCast, hpow', hpow]
  simp only [evalC, eval_X]
  push_cast
  ring

/-- **The gradient of a function equal to `r^{−a} F` off the origin.** -/
theorem cgrad_of_eq {f : Space → ℂ} {a : ℕ} {F : CP}
    (hf : ∀ y, y ≠ 0 → f y = nr a y * evalC y F) {y : Space} (hy : y ≠ 0) :
    cgrad f y = fun i => nr (a + 2) y * evalC y (hgradR a F i) := by
  funext i
  have hc : ContinuousAt (fun t : ℝ => y + t • ev i) 0 := by fun_prop
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), y + t • ev i ≠ 0 :=
    hc.eventually (isOpen_ne.mem_nhds (by simpa using hy))
  have hev : (fun t : ℝ => f (y + t • ev i)) =ᶠ[𝓝 0]
      fun t => nr a (y + t • ev i) * evalC (y + t • ev i) F := hne.mono fun t ht => hf _ ht
  exact ((hasDerivAt_line_normPow a F hy i).congr_of_eventuallyEq hev).deriv

/-! ## The rank form of `r^{−e} V` -/

section Rank

variable {B : Space → Fin 3 → ℂ} {e : ℕ} {V : Fin 3 → CP}

theorem cq_of_eq (hB : ∀ y, y ≠ 0 → B y = fun i => nr e y * evalC y (V i)) {y : Space}
    (hy : y ≠ 0) : cq B y = nr (2 * e) y * evalC y (qV V) := by
  have h := nr_mul hy e e
  rw [show e + e = 2 * e by ring] at h
  rw [cq, hB y hy, ← h]
  simp only [qV, dotProduct, Fin.sum_univ_three, map_add, map_mul]
  ring

theorem cp_of_eq (hB : ∀ y, y ≠ 0 → B y = fun i => nr e y * evalC y (V i)) {y : Space}
    (hy : y ≠ 0) : cp B y = nr (3 * e + 2) y * evalC y (pV e V) := by
  have h := nr_mul hy e (2 * e + 2)
  rw [show e + (2 * e + 2) = 3 * e + 2 by ring] at h
  rw [cp, hB y hy, cgrad_of_eq (fun z hz => cq_of_eq hB hz) hy, ← h]
  simp only [pV, dotProduct, Fin.sum_univ_three, map_add, map_mul]
  ring

theorem cw_of_eq (hB : ∀ y, y ≠ 0 → B y = fun i => nr e y * evalC y (V i)) {y : Space}
    (hy : y ≠ 0) : cw B y = nr (4 * e + 4) y * evalC y (wV e V) := by
  have h := nr_mul hy e (3 * e + 2 + 2)
  rw [show e + (3 * e + 2 + 2) = 4 * e + 4 by ring] at h
  rw [cw, hB y hy, cgrad_of_eq (fun z hz => cp_of_eq hB hz) hy, ← h]
  simp only [wV, dotProduct, Fin.sum_univ_three, map_add, map_mul]
  ring

/-- **The rank form of `B = r^{−e} V`** is `r^{−9e−12}` times the polynomial `detV e V`. -/
theorem crank_of_eq (hB : ∀ y, y ≠ 0 → B y = fun i => nr e y * evalC y (V i)) {y : Space}
    (hy : y ≠ 0) : crank B y = nr (9 * e + 12) y * evalC y (detV e V) := by
  have h1 := nr_mul hy (2 * e + 2) (3 * e + 2 + 2)
  have h2 := nr_mul hy (2 * e + 2 + (3 * e + 2 + 2)) (4 * e + 4 + 2)
  rw [show 2 * e + 2 + (3 * e + 2 + 2) + (4 * e + 4 + 2) = 9 * e + 12 by ring] at h2
  rw [crank, cgrad_of_eq (fun z hz => cq_of_eq hB hz) hy,
    cgrad_of_eq (fun z hz => cp_of_eq hB hz) hy, cgrad_of_eq (fun z hz => cw_of_eq hB hz) hy,
    ← h2, ← h1]
  simp only [detV, dotProduct, Fin.sum_univ_three, cross_apply, map_add, map_mul, map_sub,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

end Rank

/-! ## The parameter `τ` -/

theorem map_eval_VsymC (V0 V1 : Fin 3 → CP) (τ : ℂ) :
    (fun i => MvPolynomial.map (Polynomial.evalRingHom τ) (VsymC V0 V1 i)) =
      fun i => V0 i + C τ * V1 i := by
  have hc : (Polynomial.evalRingHom τ).comp Polynomial.C = RingHom.id ℂ := by
    ext c; simp
  funext i
  simp [VsymC, MvPolynomial.map_map, hc, MvPolynomial.map_id]

/-- Evaluating the `x`-variables first. -/
def evalX (y : Space) : CQ →+* ℂ[X] := MvPolynomial.eval fun k => Polynomial.C ((y k : ℝ) : ℂ)

theorem eval_evalX (y : Space) (τ : ℂ) (D : CQ) :
    (evalX y D).eval τ = evalC y (MvPolynomial.map (Polynomial.evalRingHom τ) D) := by
  have : (Polynomial.evalRingHom τ).comp (evalX y) =
      (evalC y).comp (MvPolynomial.map (Polynomial.evalRingHom τ)) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun k => ?_ <;> simp [evalX, evalC]
  exact RingHom.congr_fun this D

theorem snd_add (F G : CQ) : snd (F + G) = snd F + snd G := by
  ext m; simp [coeff_snd]

theorem coeff_one_evalX (y : Space) (D : CQ) : (evalX y D).coeff 1 = evalC y (snd D) := by
  induction D using MvPolynomial.induction_on' with
  | monomial u a =>
    have hs : snd (monomial u a) = monomial u (a.coeff 1) := by
      ext m; rw [coeff_snd, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      split_ifs <;> simp
    rw [hs]
    simp only [evalX, evalC, MvPolynomial.eval_monomial, Finsupp.prod, ← Polynomial.C_pow,
      ← map_prod, Polynomial.coeff_mul_C]
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, snd_add, map_add]

theorem hasDerivAt_eval_real (P : ℂ[X]) :
    HasDerivAt (fun τ : ℝ => P.eval (τ : ℂ)) (P.coeff 1) 0 := by
  have h := (P.hasDerivAt (((0 : ℝ) : ℂ))).comp_ofReal
  refine h.congr_deriv ?_
  rw [Complex.ofReal_zero, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
  simp

/-! ## A polynomial vanishing on `ℝ³ ∖ {0}` -/

theorem poly_eq_zero_of_eval {P : CP} (h : ∀ x : Space, x ≠ 0 → evalC x P = 0) : P = 0 := by
  have hs : ∀ _ : Fin 3, ((fun r : ℝ => (r : ℂ)) '' Set.Ioi 0).Infinite := fun _ =>
    (Set.Ioi_infinite 0).image Complex.ofReal_injective.injOn
  refine MvPolynomial.funext_set _ hs fun z hz => ?_
  have hz' : ∀ i, ∃ r : ℝ, 0 < r ∧ (r : ℂ) = z i := fun i => hz i (Set.mem_univ i)
  set x : Space := WithLp.toLp 2 fun i => (z i).re
  have hxz : (fun k => ((x k : ℝ) : ℂ)) = z := by
    funext k
    obtain ⟨r, -, hr⟩ := hz' k
    simp [x, ← hr]
  have hx : x ≠ 0 := by
    intro h0
    obtain ⟨r, hr, hrz⟩ := hz' 0
    have : x 0 = 0 := by rw [h0]; rfl
    simp [x, ← hrz] at this
    linarith
  have := h x hx
  rw [evalC, hxz] at this
  rw [this, map_zero]

/-! ## Lemma [modes] -/

/-- `Φ = r^{−a} F`. -/
def Phi (a : ℕ) (F : CP) (y : Space) : ℂ := nr a y * evalC y F

/-- The field `∇(Φ₀ + τ Φ₁)`, `Φ₀ = r^{−2ℓ−1} Ψ`, `Φ₁ = r^{−2ℓ−2j−1} η`. -/
def fieldTau (L j : ℕ) (Ψ η : CP) (τ : ℝ) : Space → Fin 3 → ℂ :=
  cgrad fun y => Phi (2 * L + 1) Ψ y + (τ : ℂ) * Phi (2 * (L + j) + 1) η y

theorem fieldTau_eq (L j : ℕ) (Ψ η : CP) (τ : ℝ) {y : Space} (hy : y ≠ 0) :
    fieldTau L j Ψ η τ y = fun i => nr (2 * (L + j) + 3) y *
      evalC y (normSq (Fin 3) ℂ ^ j * hgradR (2 * L + 1) Ψ i +
        C (τ : ℂ) * hgradR (2 * (L + j) + 1) η i) := by
  funext i
  have h := (hasDerivAt_line_normPow (2 * L + 1) Ψ hy i).add
    ((hasDerivAt_line_normPow (2 * (L + j) + 1) η hy i).const_mul (τ : ℂ))
  rw [fieldTau, cgrad, pd]
  refine (h.congr_deriv ?_).deriv
  have hpos := norm_pos_iff.mpr hy
  have hr : nr (2 * L + 1 + 2) y = nr (2 * (L + j) + 1 + 2) y * evalC y (normSq (Fin 3) ℂ ^ j) := by
    rw [map_pow, evalC_normSq, nr, nr, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_add hpos]
    congr 2; push_cast; ring
  rw [hr, show 2 * (L + j) + 1 + 2 = 2 * (L + j) + 3 by ring]
  simp only [map_add, map_mul, evalC, eval_C]
  ring

/-- **The reduction**: the hypothesis on the complex rank variation off the origin gives the
polynomial identity `snd (detV e (V₀ + τ V₁)) = 0` used by `modes_eq_one`. -/
theorem snd_eq_zero_of_rank {L j : ℕ} {Ψ η : CP}
    (hrank : ∀ x : Space, x ≠ 0 → deriv (fun τ : ℝ => crank (fieldTau L j Ψ η τ) x) 0 = 0) :
    snd (detV (2 * (L + j) + 3)
      (VsymC (fun i => normSq (Fin 3) ℂ ^ j * hgradR (2 * L + 1) Ψ i)
        (hgradR (2 * (L + j) + 1) η))) = 0 := by
  set e := 2 * (L + j) + 3
  set V0 : Fin 3 → CP := fun i => normSq (Fin 3) ℂ ^ j * hgradR (2 * L + 1) Ψ i
  set V1 : Fin 3 → CP := hgradR (2 * (L + j) + 1) η
  set D := detV e (VsymC V0 V1) with hD
  refine poly_eq_zero_of_eval fun x hx => ?_
  have hfun : (fun τ : ℝ => crank (fieldTau L j Ψ η τ) x) =
      fun τ : ℝ => nr (9 * e + 12) x * (evalX x D).eval (τ : ℂ) := by
    funext τ
    rw [crank_of_eq (fun y hy => fieldTau_eq L j Ψ η τ hy) hx, eval_evalX, hD,
      NullCone.map_detV, map_eval_VsymC]
  have hd := ((hasDerivAt_eval_real (evalX x D)).const_mul (nr (9 * e + 12) x)).deriv
  rw [← hfun, hrank x hx, coeff_one_evalX] at hd
  exact (mul_eq_zero.mp hd.symm).resolve_left (nr_ne_zero hx _)

/-- **Lemma [modes] (paper, §"The linearised equation"), with the pole test as a hypothesis.**
Let `Ψ` be a nonzero harmonic homogeneous polynomial of degree `ℓ ≥ 1` invariant under rotations
about the `z`-axis, and `η` a nonzero harmonic homogeneous polynomial of degree `ℓ + j`,
`j ≥ 1`, with `(x₁∂₂ − x₂∂₁) η = i k η`, `k ≥ 1` (complex coefficients allowed for both). Put
`Φ₀ = r^{−2ℓ−1} Ψ`, `Φ₁ = r^{−2ℓ−2j−1} η`. If `d/dτ|_{τ=0} R(∇(Φ₀ + τ Φ₁)) = 0` on `ℝ³ ∖ {0}`,
with the complex-bilinear rank form, then `j = k = 1`. -/
theorem modes_of_poleTest (hP : PoleTest) {L j k : ℕ} (hL : 1 ≤ L) (hj : 1 ≤ j) (hk : 1 ≤ k)
    {Ψ η : CP} (hH : Ψ.IsHomogeneous L) (rH : rotOp Ψ = 0)
    (lH : MvPolynomial.laplacian Ψ = 0) (nH : Ψ ≠ 0) (hh : η.IsHomogeneous (L + j))
    (rh : rotOp η = C (Complex.I * k) * η) (lh : MvPolynomial.laplacian η = 0) (nh : η ≠ 0)
    (hrank : ∀ x : Space, x ≠ 0 → deriv (fun τ : ℝ => crank (fieldTau L j Ψ η τ) x) 0 = 0) :
    j = 1 ∧ k = 1 :=
  modes_eq_one_of hP hL hj hk hH rH lH nH hh rh lh nh (snd_eq_zero_of_rank hrank)

/-! ## Negative `k`, by complex conjugation -/

/-- Complex conjugation as a ring homomorphism. -/
def cc : ℂ →+* ℂ := (starRingEnd ℂ : ℂ →+* ℂ)

theorem rotOp_map (f : CP) : rotOp (MvPolynomial.map cc f) = MvPolynomial.map cc (rotOp f) := by
  simp [rotOp, pderiv_map]

theorem laplacian_map (f : CP) :
    MvPolynomial.laplacian (MvPolynomial.map cc f) =
      MvPolynomial.map cc (MvPolynomial.laplacian f) := by
  simp [MvPolynomial.laplacian_apply, pderiv_map, map_sum]

theorem map_VsymC (V0 V1 : Fin 3 → CP) :
    (fun i => MvPolynomial.map (Polynomial.mapRingHom cc) (VsymC V0 V1 i)) =
      VsymC (fun i => MvPolynomial.map cc (V0 i)) fun i => MvPolynomial.map cc (V1 i) := by
  have h : (Polynomial.mapRingHom cc).comp Polynomial.C = Polynomial.C.comp cc :=
    RingHom.ext fun c => by simp
  funext i
  simp only [VsymC, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_map, h]
  simp

theorem snd_map (F : CQ) :
    snd (MvPolynomial.map (Polynomial.mapRingHom cc) F) = MvPolynomial.map cc (snd F) := by
  ext m
  rw [coeff_snd, MvPolynomial.coeff_map, MvPolynomial.coeff_map, coeff_snd,
    Polynomial.coe_mapRingHom, Polynomial.coeff_map]

theorem map_normSq_cc : MvPolynomial.map cc (normSq (Fin 3) ℂ) = normSq (Fin 3) ℂ := by
  simp [normSq_def]

/-- **Lemma [modes] for any nonzero `k ∈ ℤ`, with the pole test as a hypothesis**: then `j = 1`
and `k = ±1`. Negative `k` is reduced to positive `k` by complex conjugation of `Ψ` and `η`,
applied to the polynomial identity of `snd_eq_zero_of_rank`. -/
theorem modes_int_of_poleTest (hP : PoleTest) {L j : ℕ} {k : ℤ} (hL : 1 ≤ L) (hj : 1 ≤ j)
    (hk : k ≠ 0) {Ψ η : CP} (hH : Ψ.IsHomogeneous L) (rH : rotOp Ψ = 0)
    (lH : MvPolynomial.laplacian Ψ = 0) (nH : Ψ ≠ 0) (hh : η.IsHomogeneous (L + j))
    (rh : rotOp η = C (Complex.I * k) * η) (lh : MvPolynomial.laplacian η = 0) (nh : η ≠ 0)
    (hrank : ∀ x : Space, x ≠ 0 → deriv (fun τ : ℝ => crank (fieldTau L j Ψ η τ) x) 0 = 0) :
    j = 1 ∧ (k = 1 ∨ k = -1) := by
  have h0 := snd_eq_zero_of_rank hrank
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · -- conjugate
    set n := (-k).toNat with hn
    have hnk : (n : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have hinj : Function.Injective (MvPolynomial.map (σ := Fin 3) cc) :=
      MvPolynomial.map_injective _ (starRingEnd ℂ).injective
    have h0' := congrArg (MvPolynomial.map cc) h0
    rw [map_zero, ← snd_map, NullCone.map_detV, map_VsymC] at h0'
    simp only [map_mul, map_pow, map_normSq_cc] at h0'
    have e1 : ∀ i, MvPolynomial.map cc (hgradR (2 * L + 1) Ψ i) =
        hgradR (2 * L + 1) (MvPolynomial.map cc Ψ) i :=
      fun i => congrFun (NullCone.map_hgradR cc (2 * L + 1) Ψ) i
    have e2 : (fun i => MvPolynomial.map cc (hgradR (2 * (L + j) + 1) η i)) =
        hgradR (2 * (L + j) + 1) (MvPolynomial.map cc η) := NullCone.map_hgradR cc _ η
    simp only [e1] at h0'
    rw [e2] at h0'
    have := modes_eq_one_of hP (k := n) hL hj (by omega) (hH.map cc)
      (by rw [rotOp_map, rH, map_zero])
      (by rw [laplacian_map, lH, map_zero]) (fun h => nH (hinj (by rw [h, map_zero])))
      (hh.map cc) (by
        rw [rotOp_map, rh, map_mul, MvPolynomial.map_C]
        have hc : ((n : ℤ) : ℂ) = ((-k : ℤ) : ℂ) := by rw [hnk]
        push_cast at hc
        rw [hc]
        simp [cc])
      (by rw [laplacian_map, lh, map_zero]) (fun h => nh (hinj (by rw [h, map_zero]))) h0'
    exact ⟨this.1, Or.inr (by omega)⟩
  · set n := k.toNat with hn
    have hnk : (n : ℤ) = k := Int.toNat_of_nonneg hpos.le
    have := modes_eq_one_of hP (k := n) hL hj (by omega) hH rH lH nH hh (by rw [rh, ← hnk]; simp)
      lh nh h0
    exact ⟨this.1, Or.inl (by omega)⟩

end PlasmaLean.Fields.Modes
