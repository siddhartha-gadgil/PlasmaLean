/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.CylAlgebra

/-!
# Cylindrical potentials `trig(mφ) Σ c R^p (log R)^i z^j` as cylindrical polynomials

A Dommaschk-type potential is given in cylindrical coordinates `(R, φ, z)` as
`V = trig(m φ) · Σ c R^p (log R)^i z^j` with `trig ∈ {cos, sin}`, rational `c`, integer `p` and
natural `i, j`. Here `R = √(x² + y²)` (`cylR`) and `φ = arg (x + i y)` (`cylPhi`); `V` is
`cylPotential`, read literally.

* `reim m`: the real and imaginary parts of `(x + i y)^m` as `CylPoly`s (`eval_reim`), and
  `trig(m φ) R^m = Re/Im (x + i y)^m` off the axis (`trigR_eq`);
* `termPoly`: for `p ≡ m (mod 2)` the term `trig(mφ) R^p (log R)^i z^j` is `2^{-i}` times the
  value of an integer cylindrical polynomial (`term_eq`), using `log R = ½ log r₂`;
* **`cylPotential_eq_of_check`**: a kernel-checkable condition (`potCheck`: integrality,
  parity and `nf (L·V − L·s·P) = []`) giving `V = s · eval P` on `{x² + y² > 0}`.
-/

public section
noncomputable section
namespace PlasmaLean.Fields.CylAlgebra
open PlasmaLean.Fields WithLp

/-- One term `c R^p (log R)^i z^j` of a cylindrical potential. -/
structure PTerm where
  /-- Coefficient. -/
  c : ℚ
  /-- Exponent of `R`. -/
  p : ℤ
  /-- Exponent of `log R`. -/
  i : ℕ
  /-- Exponent of `z`. -/
  j : ℕ

/-- A cylindrical potential record: `a · trig(m φ) · Σ terms`. -/
structure PRec where
  /-- `cos` (`true`) or `sin` (`false`). -/
  cosine : Bool
  /-- Azimuthal mode number. -/
  m : ℕ
  /-- Coefficient `a_k`. -/
  a : ℚ
  /-- The terms `c R^p (log R)^i z^j`. -/
  terms : List PTerm

/-- `R = √(x² + y²)`. -/
@[expose] def cylR (y : Space) : ℝ := Real.sqrt (y 0 ^ 2 + y 1 ^ 2)

/-- `φ = arg (x + i y)`. -/
@[expose] def cylPhi (y : Space) : ℝ := Complex.arg ⟨y 0, y 1⟩

/-- `cos` (`true`) or `sin` (`false`). -/
@[expose] def trigFn (cosine : Bool) (t : ℝ) : ℝ := if cosine then Real.cos t else Real.sin t

/-- `Σ c R^p (log R)^i z^j`. -/
@[expose] def radialSum (ts : List PTerm) (R z : ℝ) : ℝ :=
  (ts.map fun t => (t.c : ℝ) * R ^ t.p * Real.log R ^ t.i * z ^ t.j).sum

/-- **The cylindrical potential** `trig(m φ) · Σ c R^p (log R)^i z^j`, read literally. -/
@[expose] def cylPotential (cosine : Bool) (m : ℕ) (ts : List PTerm) (y : Space) : ℝ :=
  trigFn cosine (m * cylPhi y) * radialSum ts (cylR y) (y 2)

/-! ## `(x + i y)^m` -/

/-- Multiply by `x`. -/
@[expose] def mulX (f : CylPoly) : CylPoly := f.map fun m => ⟨m.c, m.a + 1, m.b, m.j, m.s, m.q⟩
/-- Multiply by `y`. -/
@[expose] def mulY (f : CylPoly) : CylPoly := f.map fun m => ⟨m.c, m.a, m.b + 1, m.j, m.s, m.q⟩
/-- Negate. -/
@[expose] def negP (f : CylPoly) : CylPoly := f.map fun m => ⟨-m.c, m.a, m.b, m.j, m.s, m.q⟩
/-- Multiply by an integer. -/
@[expose] def smulZ (n : ℤ) (f : CylPoly) : CylPoly :=
  f.map fun m => ⟨n * m.c, m.a, m.b, m.j, m.s, m.q⟩

/-- Real and imaginary parts of `(x + i y)^m`. -/
@[expose] def reim : ℕ → CylPoly × CylPoly
  | 0 => ([⟨1, 0, 0, 0, 0, 0⟩], [])
  | m + 1 => ((mulX (reim m).1) ++ negP (mulY (reim m).2), mulY (reim m).1 ++ mulX (reim m).2)

theorem eval_mulX (f : CylPoly) (y : Space) : eval (mulX f) y = y 0 * eval f y := by
  induction f with
  | nil => simp [mulX]
  | cons m f ih =>
    simp only [mulX, List.map_cons, eval_cons] at ih ⊢
    rw [ih, Mono.eval, Mono.eval, pow_succ]; ring

theorem eval_mulY (f : CylPoly) (y : Space) : eval (mulY f) y = y 1 * eval f y := by
  induction f with
  | nil => simp [mulY]
  | cons m f ih =>
    simp only [mulY, List.map_cons, eval_cons] at ih ⊢
    rw [ih, Mono.eval, Mono.eval, pow_succ]; ring

theorem eval_negP (f : CylPoly) (y : Space) : eval (negP f) y = -eval f y := by
  induction f with
  | nil => simp [negP]
  | cons m f ih =>
    simp only [negP, List.map_cons, eval_cons] at ih ⊢
    rw [ih, Mono.eval, Mono.eval]; push_cast; ring

theorem eval_smulZ (n : ℤ) (f : CylPoly) (y : Space) : eval (smulZ n f) y = n * eval f y := by
  induction f with
  | nil => simp [smulZ]
  | cons m f ih =>
    simp only [smulZ, List.map_cons, eval_cons] at ih ⊢
    rw [ih, Mono.eval, Mono.eval]; push_cast; ring

/-- The point `x + i y`. -/
@[expose] def cplx (y : Space) : ℂ := ⟨y 0, y 1⟩

theorem eval_reim (m : ℕ) (y : Space) :
    eval (reim m).1 y = (cplx y ^ m).re ∧ eval (reim m).2 y = (cplx y ^ m).im := by
  induction m with
  | zero => simp [reim, Mono.eval]
  | succ m ih =>
    simp only [reim, eval_append, eval_mulX, eval_mulY, eval_negP, ih.1, ih.2, pow_succ,
      Complex.mul_re, Complex.mul_im, cplx]
    constructor <;> ring

/-- `trig(m φ) R^m = Re/Im (x + i y)^m`. -/
theorem trigR_eq (cosine : Bool) (m : ℕ) (y : Space) :
    trigFn cosine (m * cylPhi y) * cylR y ^ m =
      eval (if cosine then (reim m).1 else (reim m).2) y := by
  have hR : cylR y = ‖cplx y‖ := by
    rw [cylR, Complex.norm_eq_sqrt_sq_add_sq]; rfl
  have hw : cplx y ^ m = (cylR y : ℂ) ^ m * Complex.exp ((m * cylPhi y : ℝ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (cplx y)]
    rw [mul_pow, ← Complex.exp_natCast_mul, hR, cylPhi]
    congr 2
    unfold cplx; push_cast; ring
  have hre : (cplx y ^ m).re = cylR y ^ m * Real.cos (m * cylPhi y) := by
    rw [hw, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : (cplx y ^ m).im = cylR y ^ m * Real.sin (m * cylPhi y) := by
    rw [hw, ← Complex.ofReal_pow, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  cases cosine
  · simp only [trigFn, Bool.false_eq_true, ↓reduceIte, (eval_reim m y).2, him]; ring
  · simp only [trigFn, ↓reduceIte, (eval_reim m y).1, hre]; ring

/-! ## One term -/

/-- Shift exponents: multiply by `z^j r₂^s (log r₂)^q`. -/
@[expose] def shiftP (j : ℕ) (s : ℤ) (q : ℕ) (f : CylPoly) : CylPoly :=
  f.map fun m => ⟨m.c, m.a, m.b, m.j + j, m.s + s, m.q + q⟩

theorem eval_shiftP (j : ℕ) (s : ℤ) (q : ℕ) (f : CylPoly) {y : Space} (hy : r2 y ≠ 0) :
    eval (shiftP j s q f) y = y 2 ^ j * r2 y ^ s * Real.log (r2 y) ^ q * eval f y := by
  induction f with
  | nil => simp [shiftP]
  | cons m f ih =>
    simp only [shiftP, List.map_cons, eval_cons] at ih ⊢
    rw [ih, Mono.eval, Mono.eval, pow_add, zpow_add₀ hy, pow_add]; ring

/-- The integer polynomial of the term `t` of `trig(m φ) F`: its value is `2^i` times the
term. -/
@[expose] def termPoly (cosine : Bool) (m : ℕ) (t : PTerm) : CylPoly :=
  shiftP t.j ((t.p - m) / 2) t.i (if cosine then (reim m).1 else (reim m).2)

theorem cylR_sq (y : Space) : cylR y ^ 2 = r2 y := by
  rw [cylR, Real.sq_sqrt (by positivity)]; rfl

theorem cylR_pos {y : Space} (hy : y ∈ domain) : 0 < cylR y := by
  rw [cylR]; exact Real.sqrt_pos.mpr hy

/-- **One term**: for `p ≡ m (mod 2)`,
`trig(m φ) · c R^p (log R)^i z^j = c 2^{-i} · eval (termPoly …)`. -/
theorem term_eq (cosine : Bool) (m : ℕ) (t : PTerm) (hpar : (t.p - m) % 2 = 0) {y : Space}
    (hy : y ∈ domain) :
    trigFn cosine (m * cylPhi y) *
        ((t.c : ℝ) * cylR y ^ t.p * Real.log (cylR y) ^ t.i * y 2 ^ t.j) =
      (t.c : ℝ) / 2 ^ t.i * eval (termPoly cosine m t) y := by
  have hr : r2 y ≠ 0 := ne_of_gt hy
  have hR := cylR_pos hy
  set s := (t.p - m) / 2 with hs
  have hp : t.p = m + 2 * s := by omega
  have hRp : cylR y ^ t.p = cylR y ^ m * r2 y ^ s := by
    rw [hp, zpow_add₀ hR.ne', zpow_natCast, zpow_mul, ← cylR_sq y]
    norm_cast
  have hlog : Real.log (cylR y) = Real.log (r2 y) / 2 := by
    rw [cylR, Real.log_sqrt (by positivity)]; rfl
  rw [termPoly, eval_shiftP _ _ _ _ hr, ← hs, ← trigR_eq, hRp, hlog, div_pow]
  field_simp

/-- **The potential as a combination of integer polynomials.** -/
theorem cylPotential_eq_sum (cosine : Bool) (m : ℕ) (ts : List PTerm)
    (hpar : ∀ t ∈ ts, (t.p - m) % 2 = 0) {y : Space} (hy : y ∈ domain) :
    cylPotential cosine m ts y =
      (ts.map fun t => (t.c : ℝ) / 2 ^ t.i * eval (termPoly cosine m t) y).sum := by
  induction ts with
  | nil => simp [cylPotential, radialSum]
  | cons t ts ih =>
    simp only [List.forall_mem_cons] at hpar
    have := ih hpar.2
    simp only [cylPotential, radialSum, List.map_cons, List.sum_cons, mul_add] at this ⊢
    rw [← this, term_eq cosine m t hpar.1 hy]

/-! ## The check -/

/-- The integer polynomial `L · V` (valid when every `L c 2^{-i}` is an integer). -/
@[expose] def scaledPoly (cosine : Bool) (m : ℕ) (ts : List PTerm) (L : ℚ) : CylPoly :=
  ts.flatMap fun t => smulZ (L * t.c / 2 ^ t.i).num (termPoly cosine m t)

/-- **Kernel-checkable agreement** of `trig(m φ) F` with `s · eval P`, scaled by `L`. -/
@[expose] def potCheck (cosine : Bool) (m : ℕ) (ts : List PTerm) (L s : ℚ) (P : CylPoly) :
    Bool :=
  (L != 0) && ((L * s).den == 1) &&
    ts.all (fun t => ((t.p - m) % 2 == 0) && ((L * t.c / 2 ^ t.i).den == 1)) &&
    (nf (scaledPoly cosine m ts L ++ smulZ (-(L * s).num) P)).isEmpty

theorem eval_flatMap' {α : Type*} (l : List α) (g : α → CylPoly) (y : Space) :
    eval (l.flatMap g) y = (l.map fun t => eval (g t) y).sum := by
  induction l with
  | nil => rfl
  | cons t l ih => simp [List.flatMap_cons, ih]

theorem int_cast_of_den {q : ℚ} (h : q.den = 1) : ((q.num : ℤ) : ℝ) = (q : ℝ) := by
  have : (q.num : ℚ) = q := by rwa [Rat.den_eq_one_iff] at h
  exact_mod_cast this

/-- **`trig(m φ) F = s · eval P` on `{x² + y² > 0}`**, from the kernel check. -/
theorem cylPotential_eq_of_check {cosine : Bool} {m : ℕ} {ts : List PTerm} {L s : ℚ}
    {P : CylPoly} (h : potCheck cosine m ts L s P = true) {y : Space} (hy : y ∈ domain) :
    cylPotential cosine m ts y = (s : ℝ) * eval P y := by
  simp only [potCheck, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.all_eq_true,
    List.isEmpty_iff] at h
  obtain ⟨⟨⟨hL, hLs⟩, hts⟩, hnf⟩ := h
  have hpar : ∀ t ∈ ts, (t.p - m) % 2 = 0 := fun t ht => (hts t ht).1
  have h0 := eval_eq_zero_of_nf hnf (ne_of_gt hy)
  rw [eval_append, eval_smulZ, Int.cast_neg, int_cast_of_den hLs, scaledPoly, eval_flatMap'] at h0
  have hsum : (ts.map fun t => eval (smulZ (L * t.c / 2 ^ t.i).num (termPoly cosine m t)) y).sum
      = (L : ℝ) * cylPotential cosine m ts y := by
    rw [cylPotential_eq_sum cosine m ts hpar hy, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    rw [eval_smulZ, int_cast_of_den (hts t ht).2]
    push_cast; ring
  rw [hsum] at h0
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL
  push_cast at h0
  apply mul_left_cancel₀ hL'
  linear_combination h0

end PlasmaLean.Fields.CylAlgebra
