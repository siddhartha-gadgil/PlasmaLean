/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.DommaschkBounceTaylor

/-!
# Exact integer mirror of the sparse Taylor-model evaluator

Every model of `DommaschkBounceTaylor` that occurs in a slab certificate is dyadic: the inputs
are `ofDyadic bits …` literals and `Format.fit` rounds to the grid `2^-bits`. This file evaluates
the same arithmetic on integer numerators (`IModel`, read through `IModel.toModel`) and proves
that the result is **exactly** the rational one (`imul_eq`, `iadd_eq`, `iscale_eq`, `ipoly_eq`),
not merely an enclosure. A certificate checked here therefore certifies the very same published
models as the rational evaluator.

The checker `check F a k p outs` reads the integer inputs off the rational ones, packs every
model into one natural number (Kronecker substitution, `PM`), builds one lazy table of monomials
`u^a z^b c^c s^d` (nested in the order of `term`, so every power and partial product is formed
once and reused), and verifies the published suffix models `outs` chunk by chunk in the order of
`Blocks.chunk`. Each packed operation is exact whenever its runtime range checks pass (`Good`:
`pmul_good`, `pscale_good`, `padd_good`), and `blocks_of_check` turns one Boolean kernel fact
into the `Blocks` certificate. All functions use structural recursion and `Nat` literal
arithmetic in the hot path, so that the kernel evaluates them with GMP.

`checkMany` checks several polynomials on the same inputs with ONE table, so that a monomial
common to several polynomials is formed once; `blocks_of_checkMany` projects each certificate
out of the single kernel fact through a structural membership proof.

The published models are compared on packed numerators (`outBEq`), without rational arithmetic
on the computed side. The checks are sound but deliberately incomplete: `check` and `checkMany`
refuse (return `false`, so the certificate does not compile) when an input model is not dyadic
at `F.bits` or has a negative radius, when a multiplied model has an empty coefficient list,
when a coefficient leaves the digit range `|c| < 2^(2·bits+95)`, or when a published model is
not on the grid `2^-bits`.

The same packed arithmetic checks harmonic Horner steps `addModel (F.mul a x) q` (rounded
product, exact sum): `pstep`, `hsteps` and `checkStep` read the published models into packed form
with `PM.ofModel` (no rational arithmetic), and `matches_of_checkStep` gives the `Matches` fact
of one step; whole runs are in `DommaschkHornerFast`.

**Sanity.** `check_fixture` (the first radial-field monomial on the clock fixture), the same
enclosure projected from a shared check (`checkMany_fixture`), and the rejected fixture
`check_rejects_fixture`.
-/

@[expose] public section
namespace PlasmaLean.Design.DommaschkBounceTaylor.Fast

open Certificates Certificates.TrajectoryTaylorModel
open DommaschkKam.DkPoly (Tm SP)

/-! ## Integer coefficient lists -/

/-- Absolute value of an integer through its natural magnitude. -/
def zabs (a : ℤ) : ℤ := Int.ofNat a.natAbs

/-- Coefficientwise sum, with the length conventions of `QPoly.add`. -/
def zadd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => Int.add a b :: zadd p q

/-- Multiplication of every coefficient by an integer. -/
def zscale (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => Int.mul c a :: zscale c p

/-- Product, with the recursion and length conventions of `QPoly.mul`. -/
def zmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => zadd (zscale a q) (0 :: zmul p q)

/-- Coefficient ℓ¹ norm. -/
def zabs1 : List ℤ → ℤ
  | [] => 0
  | a :: p => Int.add (zabs a) (zabs1 p)

/-- Floor quotients by `T` of the first `n` numerators. -/
def zfloor (T : ℤ) : ℕ → List ℤ → List ℤ
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, c :: cs => Int.ediv c T :: zfloor T n cs

/-- Numerator of the coefficient mass discarded by `zfloor T n`: remainders of the kept
coefficients and absolute values of the truncated ones. -/
def zloss (T : ℤ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | 0, c :: cs => Int.add (zabs c) (zloss T 0 cs)
  | n + 1, c :: cs => Int.add (Int.emod c T) (zloss T n cs)

/-! ## Integer models -/

/-- A dyadic Taylor model by its integer numerators at the common denominator `2^bits`. -/
structure IModel where
  /-- Ascending coefficient numerators. -/
  coeffs : List ℤ
  /-- Numerator of the error radius. -/
  err : ℤ

/-- The rational model with these numerators; this is literally `ofDyadic`. -/
def IModel.toModel (bits : ℕ) (m : IModel) : Model := ofDyadic bits m.coeffs m.err

/-- `Format.fit` of the model with numerators `C`, error numerator `N` and denominator
`2^bits · T`: floor the kept coefficients, charge the rest, round the radius upward. -/
def ifit (deg T : ℕ) (C : List ℤ) (N : ℤ) : IModel :=
  ⟨zfloor (Int.ofNat T) (deg + 1) C,
   Int.neg (Int.ediv (Int.neg (Int.add N (zloss (Int.ofNat T) (deg + 1) C))) (Int.ofNat T))⟩

/-- Mirror of `Format.mul`. -/
def imul (F : Format) (A B : IModel) : IModel :=
  ifit F.degree (Nat.pow 2 F.bits) (zmul A.coeffs B.coeffs)
    (Int.add (Int.mul A.err (Int.add (zabs1 B.coeffs) B.err)) (Int.mul B.err (zabs1 A.coeffs)))

/-- Mirror of `Format.add`. -/
def iadd (F : Format) (A B : IModel) : IModel :=
  ifit F.degree 1 (zadd A.coeffs B.coeffs) (Int.add A.err B.err)

/-- Mirror of `F.mul (constant q)`, for any rational weight `q`. -/
def iscale (F : Format) (q : ℚ) (B : IModel) : IModel :=
  ifit F.degree q.den (zmul [q.num] B.coeffs) (Int.mul B.err (zabs q.num))

/-- Numerators of `constant 1`. -/
def ione (bits : ℕ) : IModel := ⟨[Int.ofNat (Nat.pow 2 bits)], 0⟩

/-- Numerators of `constant 0`. -/
def izero : IModel := ⟨[0], 0⟩

/-- Mirror of `Format.pow`. -/
def ipow (F : Format) (x : IModel) : ℕ → IModel
  | 0 => ione F.bits
  | n + 1 => imul F (ipow F x n) x

/-- Integer numerators of the four input models. -/
structure IInputs where
  /-- Numerators of the `u` model. -/
  u : IModel
  /-- Numerators of the `z` model. -/
  z : IModel
  /-- Numerators of the `cos` model. -/
  cos : IModel
  /-- Numerators of the `sin` model. -/
  sin : IModel

/-- The rational inputs with these numerators. -/
def IInputs.toInputs (bits : ℕ) (ia : IInputs) : Inputs :=
  ⟨ia.u.toModel bits, ia.z.toModel bits, ia.cos.toModel bits, ia.sin.toModel bits⟩

/-- Mirror of the monomial product nested as in `term`: `((u^a · z^b) · c^c) · s^d`. -/
def imono (F : Format) (ia : IInputs) (a b c d : ℕ) : IModel :=
  imul F (imul F (imul F (ipow F ia.u a) (ipow F ia.z b)) (ipow F ia.cos c)) (ipow F ia.sin d)

/-- Mirror of `poly`, without sharing (the reference for the table evaluator). -/
def ipoly (F : Format) (ia : IInputs) : SP → IModel
  | [] => izero
  | m :: ms => iadd F (iscale F m.q (imono F ia m.a m.b m.c m.d)) (ipoly F ia ms)

/-! ## Comparison with the published rational models -/

/-- Equality test of integers by their constructors. -/
def ibeq : ℤ → ℤ → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.negSucc a, Int.negSucc b => Nat.beq a b
  | _, _ => false

/-- Equality test of rationals by their normal forms. -/
def qbeq (x y : ℚ) : Bool := ibeq x.num y.num && Nat.beq x.den y.den

/-- Equality test of rational coefficient lists. -/
def qlbeq : List ℚ → List ℚ → Bool
  | [], [] => true
  | x :: p, y :: q => qbeq x y && qlbeq p q
  | _, _ => false

/-- Equality test of models. -/
def modelBEq (m v : Model) : Bool := qlbeq m.poly v.poly && qbeq m.radius v.radius

/-- Candidate numerators of a rational model (exact when the model is dyadic). -/
def IModel.ofModel (bits : ℕ) (m : Model) : IModel :=
  ⟨m.poly.map fun c => Int.ediv (Int.mul c.num (Int.ofNat (Nat.pow 2 bits))) (Int.ofNat c.den),
   Int.ediv (Int.mul m.radius.num (Int.ofNat (Nat.pow 2 bits))) (Int.ofNat m.radius.den)⟩

/-- Candidate numerators of rational inputs. -/
def IInputs.ofInputs (bits : ℕ) (a : Inputs) : IInputs :=
  ⟨.ofModel bits a.u, .ofModel bits a.z, .ofModel bits a.cos, .ofModel bits a.sin⟩

/-- The integer inputs read back exactly to the rational ones. -/
def inputsBEq (bits : ℕ) (ia : IInputs) (a : Inputs) : Bool :=
  modelBEq (ia.u.toModel bits) a.u && modelBEq (ia.z.toModel bits) a.z &&
    modelBEq (ia.cos.toModel bits) a.cos && modelBEq (ia.sin.toModel bits) a.sin

/-! ## Exactness of the mirror -/

theorem ibeq_eq {x y : ℤ} (h : ibeq x y = true) : x = y := by
  cases x <;> cases y <;> simp_all [ibeq]

theorem qbeq_eq {x y : ℚ} (h : qbeq x y = true) : x = y := by
  simp only [qbeq, Bool.and_eq_true] at h
  exact Rat.ext (ibeq_eq h.1) (Nat.eq_of_beq_eq_true h.2)

theorem qlbeq_eq : ∀ {p q : List ℚ}, qlbeq p q = true → p = q
  | [], [], _ => rfl
  | x :: p, y :: q, h => by
    simp only [qlbeq, Bool.and_eq_true] at h
    rw [qbeq_eq h.1, qlbeq_eq h.2]
  | [], _ :: _, h => by simp [qlbeq] at h
  | _ :: _, [], h => by simp [qlbeq] at h

theorem modelBEq_eq {m v : Model} (h : modelBEq m v = true) : m = v := by
  simp only [modelBEq, Bool.and_eq_true] at h
  cases m; cases v
  simp only at h
  rw [qlbeq_eq h.1, qbeq_eq h.2]

/-- Coefficients `u · aᵢ` of an integer list. -/
def qOf (u : ℚ) (L : List ℤ) : List ℚ := L.map fun (a : ℤ) => u * (a : ℚ)

theorem toModel_eq (bits : ℕ) (m : IModel) :
    m.toModel bits = ⟨qOf (1 / 2 ^ bits) m.coeffs, (m.err : ℚ) / 2 ^ bits⟩ := by
  simp [IModel.toModel, ofDyadic, QPoly.scale, qOf, List.map_map, Function.comp_def]

theorem add_qOf (u : ℚ) : ∀ A B : List ℤ, QPoly.add (qOf u A) (qOf u B) = qOf u (zadd A B)
  | [], B => by simp [qOf, QPoly.add, zadd]
  | a :: A, [] => by simp [qOf, QPoly.add, zadd]
  | a :: A, b :: B => by
    have := add_qOf u A B
    simp only [qOf, List.map_cons, QPoly.add, zadd, Int.add_def, Int.cast_add] at this ⊢
    rw [this, mul_add]

theorem scale_qOf (u c : ℚ) (a : ℤ) (B : List ℤ) (hc : c = u * a) (v : ℚ) :
    QPoly.scale c (qOf v B) = qOf (u * v) (zscale a B) := by
  induction B with
  | nil => simp [QPoly.scale, qOf, zscale]
  | cons b B ih =>
    simp only [QPoly.scale, qOf, List.map_cons, zscale, Int.mul_def, Int.cast_mul] at ih ⊢
    rw [ih, hc]; ring_nf

theorem mul_qOf (u v : ℚ) : ∀ A B : List ℤ, QPoly.mul (qOf u A) (qOf v B) = qOf (u * v) (zmul A B)
  | [], B => by simp [qOf, QPoly.mul, zmul]
  | a :: A, B => by
    have ih := mul_qOf u v A B
    have hs := scale_qOf u (u * a) a B rfl v
    simp only [qOf, List.map_cons, QPoly.mul, zmul] at ih hs ⊢
    rw [hs, ih, show (0 : ℚ) = u * v * ((0 : ℤ) : ℚ) by simp]
    exact add_qOf (u * v) (zscale a B) (0 :: zmul A B) |>.trans (by simp [qOf])

/-- `Int.ediv` is `/`. -/
theorem ediv_eq (a b : ℤ) : Int.ediv a b = a / b := rfl

/-- `Int.emod` is `%`. -/
theorem emod_eq (a b : ℤ) : Int.emod a b = a % b := rfl

/-- `Int.neg` is `-`. -/
theorem neg_eq (a : ℤ) : Int.neg a = -a := rfl

theorem zabs_cast (a : ℤ) : ((zabs a : ℤ) : ℚ) = |(a : ℚ)| := by
  rw [zabs, Int.ofNat_eq_natCast, Int.natCast_natAbs, Int.cast_abs]

theorem magnitude_qOf {u : ℚ} (hu : 0 ≤ u) : ∀ L : List ℤ, magnitude (qOf u L) = u * zabs1 L
  | [] => by simp [qOf, magnitude, zabs1]
  | a :: L => by
    have := magnitude_qOf hu L
    simp only [qOf, List.map_cons, magnitude, zabs1, Int.add_def, Int.cast_add] at this ⊢
    rw [this, abs_mul, abs_of_nonneg hu, zabs_cast]; ring

theorem difference_cons (x y : ℚ) (p q : List ℚ) :
    difference (x :: p) (y :: q) = (x - y) :: difference p q := by
  simp [difference, QPoly.scale, QPoly.add, sub_eq_add_neg]

theorem difference_nil (p : List ℚ) : difference p [] = p := by
  cases p <;> simp [difference, QPoly.scale, QPoly.add]

theorem zfloor_eq (T : ℤ) : ∀ (n : ℕ) (C : List ℤ),
    zfloor T n C = (C.take n).map fun c => c / T
  | 0, _ => by simp [zfloor]
  | _ + 1, [] => by simp [zfloor]
  | n + 1, c :: cs => by rw [zfloor, zfloor_eq T n cs, ediv_eq]; rfl

theorem zloss_zero (T : ℤ) : ∀ C : List ℤ, zloss T 0 C = zabs1 C
  | [] => rfl
  | c :: cs => by rw [zloss, zabs1, zloss_zero T cs]

theorem magnitude_loss {u : ℚ} (hu : 0 ≤ u) {T : ℕ} (hT : 0 < T) : ∀ (n : ℕ) (C : List ℤ),
    magnitude (difference (qOf u C) (qOf (u * T) (zfloor (Int.ofNat T) n C))) =
      u * zloss (Int.ofNat T) n C
  | 0, [] => by simp [qOf, zfloor, zloss, difference, QPoly.scale, QPoly.add, magnitude]
  | _ + 1, [] => by simp [qOf, zfloor, zloss, difference, QPoly.scale, QPoly.add, magnitude]
  | 0, c :: cs => by
    rw [show zfloor (Int.ofNat T) 0 (c :: cs) = [] from rfl, show qOf (u * T) [] = [] from rfl,
      difference_nil, magnitude_qOf hu, zloss_zero]
  | n + 1, c :: cs => by
    have ih := magnitude_loss hu hT n cs
    have hT' : (T : ℤ) ≠ 0 := by exact_mod_cast hT.ne'
    have hm : (c : ℚ) - (T : ℚ) * ((c / (T : ℤ) : ℤ) : ℚ) = ((c % (T : ℤ) : ℤ) : ℚ) := by
      rw [Int.emod_def]; push_cast; ring
    have hnn : (0 : ℚ) ≤ ((c % (T : ℤ) : ℤ) : ℚ) := by exact_mod_cast Int.emod_nonneg c hT'
    simp only [zfloor, zloss, qOf, List.map_cons, difference_cons, magnitude, Int.add_def,
      Int.cast_add, ediv_eq, emod_eq, Int.ofNat_eq_natCast] at ih ⊢
    rw [ih, show u * (c : ℚ) - u * (T : ℚ) * ((c / (T : ℤ) : ℤ) : ℚ) =
      u * ((c % (T : ℤ) : ℤ) : ℚ) by rw [← hm]; ring, abs_mul, abs_of_nonneg hu,
      abs_of_nonneg hnn]
    ring

/-- Fitting a model with numerators over `2^bits · T` is `ifit`. -/
theorem fit_eq (F : Format) {T : ℕ} (hT : 0 < T) (C : List ℤ) (N : ℤ) :
    F.fit ⟨qOf (1 / (2 ^ F.bits * T)) C, (N : ℚ) / (2 ^ F.bits * T)⟩ =
      (ifit F.degree T C N).toModel F.bits := by
  have hS : (0 : ℚ) < 2 ^ F.bits := by positivity
  have hS0 : (2 : ℚ) ^ F.bits ≠ 0 := hS.ne'
  have hTq : (0 : ℚ) < T := by exact_mod_cast hT
  have hT0 : (T : ℚ) ≠ 0 := hTq.ne'
  have hu : (0 : ℚ) ≤ 1 / (2 ^ F.bits * T) := by positivity
  have hp : ((qOf (1 / (2 ^ F.bits * T)) C).take (F.degree + 1)).map
      (fun a => (⌊a * 2 ^ F.bits⌋ : ℚ) / 2 ^ F.bits) =
      qOf (1 / 2 ^ F.bits) (zfloor (Int.ofNat T) (F.degree + 1) C) := by
    rw [zfloor_eq, qOf, qOf, ← List.map_take, List.map_map, List.map_map]
    apply List.map_congr_left
    intro c _
    simp only [Function.comp_apply]
    rw [show 1 / (2 ^ F.bits * (T : ℚ)) * c * 2 ^ F.bits = (c : ℚ) / ((T : ℕ) : ℚ) by
      field_simp, Rat.floor_intCast_div_natCast, Int.ofNat_eq_natCast]
    ring
  have hp' : qOf (1 / 2 ^ F.bits) (zfloor (Int.ofNat T) (F.degree + 1) C) =
      qOf (1 / (2 ^ F.bits * T) * T) (zfloor (Int.ofNat T) (F.degree + 1) C) := by
    congr 1; field_simp
  rw [toModel_eq]
  simp only [Format.fit, Format.scale, ifit]
  rw [hp, Model.mk.injEq]
  refine ⟨rfl, ?_⟩
  rw [hp', magnitude_loss hu hT]
  rw [show ((N : ℚ) / (2 ^ F.bits * T) + 1 / (2 ^ F.bits * T) *
      (zloss (Int.ofNat T) (F.degree + 1) C : ℚ)) * 2 ^ F.bits =
      ((N + zloss (Int.ofNat T) (F.degree + 1) C : ℤ) : ℚ) / ((T : ℕ) : ℚ) by
    push_cast; field_simp, Rat.ceil_intCast_div_natCast]
  simp only [neg_eq, ediv_eq, Int.add_def, Int.ofNat_eq_natCast]

theorem two_pow_cast (bits : ℕ) : ((Nat.pow 2 bits : ℕ) : ℚ) = 2 ^ bits := by
  simp [Nat.pow_eq]

/-- **Exact product.** -/
theorem imul_eq (F : Format) (A B : IModel) :
    F.mul (A.toModel F.bits) (B.toModel F.bits) = (imul F A B).toModel F.bits := by
  have hS : (0 : ℚ) < 2 ^ F.bits := by positivity
  have hS0 : (2 : ℚ) ^ F.bits ≠ 0 := hS.ne'
  rw [imul, ← fit_eq F (by rw [Nat.pow_eq]; exact Nat.two_pow_pos _), Format.mul, toModel_eq,
    toModel_eq, two_pow_cast]
  congr 1
  simp only [mulModel, mul_qOf, magnitude_qOf (by positivity : (0 : ℚ) ≤ 1 / 2 ^ F.bits),
    Model.mk.injEq]
  constructor
  · congr 1; field_simp
  · push_cast [Int.add_def, Int.mul_def]; field_simp

/-- **Exact sum.** -/
theorem iadd_eq (F : Format) (A B : IModel) :
    F.add (A.toModel F.bits) (B.toModel F.bits) = (iadd F A B).toModel F.bits := by
  rw [iadd, ← fit_eq F Nat.one_pos, Format.add, toModel_eq, toModel_eq]
  congr 1
  simp only [addModel, add_qOf, Nat.cast_one, mul_one, Model.mk.injEq, true_and]
  push_cast [Int.add_def]; ring

/-- **Exact rational weight.** -/
theorem iscale_eq (F : Format) (q : ℚ) (B : IModel) :
    F.mul (constant q) (B.toModel F.bits) = (iscale F q B).toModel F.bits := by
  have hS : (0 : ℚ) < 2 ^ F.bits := by positivity
  have hS0 : (2 : ℚ) ^ F.bits ≠ 0 := hS.ne'
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hd0 : (q.den : ℚ) ≠ 0 := hd.ne'
  have hq : [q] = qOf (1 / q.den) [q.num] := by
    simp only [qOf, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rw [one_div_mul_eq_div]; exact (Rat.num_div_den q).symm
  have habs : |q| = |(q.num : ℚ)| / q.den := by
    conv_lhs => rw [← Rat.num_div_den q]
    rw [abs_div, Nat.abs_cast]
  rw [iscale, ← fit_eq F q.den_pos, Format.mul, toModel_eq]
  congr 1
  simp only [mulModel, constant, exactPoly, Model.mk.injEq]
  constructor
  · rw [hq, mul_qOf]; congr 1; field_simp
  · simp only [magnitude, zabs_cast, Int.mul_def, Int.cast_mul, add_zero, zero_mul, zero_add,
      habs]
    field_simp

theorem ione_eq (bits : ℕ) : (ione bits).toModel bits = constant 1 := by
  rw [toModel_eq]
  simp [ione, constant, exactPoly, qOf, Nat.pow_eq]

theorem izero_eq (bits : ℕ) : izero.toModel bits = constant 0 := by
  rw [toModel_eq]
  simp [izero, constant, exactPoly, qOf]

theorem ipow_eq (F : Format) (x : IModel) :
    ∀ n, F.pow (x.toModel F.bits) n = (ipow F x n).toModel F.bits
  | 0 => (ione_eq F.bits).symm
  | n + 1 => by rw [Format.pow, ipow_eq F x n, imul_eq, ipow]

theorem imono_eq (F : Format) (ia : IInputs) (m : Tm) :
    term F (ia.toInputs F.bits) m =
      (iscale F m.q (imono F ia m.a m.b m.c m.d)).toModel F.bits := by
  simp only [term, IInputs.toInputs, ipow_eq, imul_eq, iscale_eq, imono]

theorem ipoly_eq (F : Format) (ia : IInputs) :
    ∀ p, poly F (ia.toInputs F.bits) p = (ipoly F ia p).toModel F.bits
  | [] => (izero_eq F.bits).symm
  | m :: ms => by rw [poly, ipoly, ipoly_eq F ia ms, imono_eq, iadd_eq]
/-! ## Packed numerators (Kronecker substitution)

The kernel evaluates `Nat` literals with GMP at almost no cost per operation, while every
unfolding of a definition (and in particular every `Int` constructor match) costs a whole
reduction step. A model is therefore stored as ONE natural number: digit `k` of `p` in base
`X = 2^W` is `cₖ + β` with `β = X / 2`. A product of two models is then one `Nat`
multiplication (with offset corrections), followed by mask arithmetic on all digits at once for
the rounding of `Format.fit` (`fitS`, `absSum`). `PM.toI` reads a packed model back as an
`IModel`; `Good m a` says that it reads back to `a` whenever its validity flag is set. -/

/-- Digit width of the packed representation. -/
def digitBits (bits : ℕ) : ℕ := 2 * bits + 96

/-- Base `X = 2^W` of the packed representation. -/
def base (bits : ℕ) : ℕ := Nat.pow 2 (digitBits bits)

/-- Digit offset `β = X / 2`: digit `e` stands for the integer `e - β`. -/
def half (bits : ℕ) : ℕ := Nat.pow 2 (2 * bits + 95)

/-- Distance of natural numbers. -/
def ndist (a b : ℕ) : ℕ := Nat.add (Nat.sub a b) (Nat.sub b a)

/-- Minimum by `Nat.ble`. -/
def nmin (a b : ℕ) : ℕ := bif Nat.ble a b then a else b

/-- Maximum by `Nat.ble`. -/
def nmax (a b : ℕ) : ℕ := bif Nat.ble a b then b else a

/-- Packed offsets `Σ_{k<n} β X^k`. -/
def bias (β X : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.add β (Nat.mul X (bias β X n))

/-- The `n` digits of `p` in base `X`. -/
def dig (X : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, p => Nat.mod p X :: dig X n (Nat.div p X)

/-- Offset digits as integers. -/
def ub (β : ℕ) (l : List ℕ) : List ℤ := l.map fun (e : ℕ) => (e : ℤ) - (β : ℤ)

/-- Rounding of `±nu · cₖ / den` for the `n` offset digits of `p`. -/
def scR (X β nu den : ℕ) (neg : Bool) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 0)
  | n + 1, p =>
    let e := Nat.mod p X
    let y := bif neg then Nat.sub (Nat.add (Nat.mul nu β) (Nat.mul den β)) (Nat.mul nu e)
      else Nat.sub (Nat.add (Nat.mul nu e) (Nat.mul den β)) (Nat.mul nu β)
    let t := scR X β nu den neg n (Nat.div p X)
    (Nat.add (Nat.div y den) (Nat.mul X t.1), Nat.add (Nat.mod y den) t.2)

/-- Sum of the absolute values of the `n` offset digits of `T`, by masks (no digit loop). -/
def absSum (X β n T : ℕ) : ℕ :=
  let low := Nat.land T (bias (Nat.sub β 1) X n)
  let pos := Nat.div (Nat.sub T low) β
  let neg := Nat.sub (bias 1 X n) pos
  let lowNeg := Nat.land low (Nat.mul neg (Nat.sub β 1))
  Nat.mod (Nat.add (Nat.sub low lowNeg) (Nat.sub (Nat.mul neg β) lowNeg)) (Nat.sub X 1)

/-- Rounding of the `r` offset digits of `D` to `k` digits on the grid `S`, by masks: the
packed offset floor quotients and the discarded numerator mass (remainders of the kept digits,
then the truncated digits). -/
def fitS (S β X k r D : ℕ) : ℕ × ℕ :=
  let kk := nmin k r
  let Xk := Nat.pow X kk
  let K := Nat.mod D Xk
  let Kl := Nat.land K (bias (Nat.sub S 1) X kk)
  (Nat.add (Nat.div (Nat.sub K Kl) S) (bias (Nat.sub β (Nat.div β S)) X kk),
   Nat.add (Nat.mod Kl (Nat.sub X 1)) (absSum X β (Nat.sub r kk) (Nat.div D Xk)))

/-- A packed dyadic model: `n` offset digits in `p`, the error numerator, a bound on the
absolute values of the coefficients, and the validity flag of the computation. -/
structure PM where
  /-- Number of coefficients. -/
  n : ℕ
  /-- Packed offset coefficient numerators. -/
  p : ℕ
  /-- Error numerator. -/
  err : ℕ
  /-- Bound on the absolute values of the coefficient numerators. -/
  bd : ℕ
  /-- All range conditions of the computation hold. -/
  ok : Bool

/-- The integer model of a packed model. -/
def PM.toI (bits : ℕ) (m : PM) : IModel :=
  ⟨ub (half bits) (dig (base bits) m.n m.p), Int.ofNat m.err⟩

/-- Packed `Format.mul`: one product of packed numbers, then the rounding pass. -/
def pmul (F : Format) (A B : PM) : PM :=
  let X := base F.bits
  let β := half F.bits
  let S := Nat.pow 2 F.bits
  let nC := Nat.sub (Nat.add A.n B.n) 1
  let la := absSum X β A.n A.p
  let lb := absSum X β B.n B.p
  let bA := bias β X A.n
  let bB := bias β X B.n
  let D := Nat.sub (Nat.add (Nat.add (Nat.mul A.p B.p) (Nat.mul bA bB)) (bias β X nC))
    (Nat.add (Nat.mul bA B.p) (Nat.mul bB A.p))
  let r := fitS S β X (F.degree + 1) nC D
  ⟨nmin nC (F.degree + 1), r.1,
   Nat.div (Nat.add (Nat.add (Nat.add (Nat.mul A.err (Nat.add lb B.err)) (Nat.mul B.err la)) r.2)
     (Nat.sub S 1)) S,
   Nat.add (Nat.div (Nat.mul la lb) S) 1,
   A.ok && B.ok && Nat.blt 0 A.n && Nat.blt 0 B.n && Nat.blt (Nat.mul la lb) β &&
     Nat.blt (Nat.mul A.n A.bd) (Nat.sub X 1) && Nat.blt (Nat.mul B.n B.bd) (Nat.sub X 1) &&
     Nat.blt (Nat.mul (F.degree + 1) S) (Nat.sub X 1)⟩

/-- Sign of an integer. -/
def isNeg : ℤ → Bool
  | Int.ofNat _ => false
  | Int.negSucc _ => true

/-- Packed `F.mul (constant q)`. -/
def pscale (F : Format) (q : ℚ) (B : PM) : PM :=
  let X := base F.bits
  let β := half F.bits
  let nu := q.num.natAbs
  let den := q.den
  let r := scR X β nu den (isNeg q.num) B.n B.p
  ⟨B.n, r.1, Nat.div (Nat.add (Nat.add (Nat.mul B.err nu) r.2) (Nat.sub den 1)) den,
   Nat.add (Nat.div (Nat.mul nu B.bd) den) 1,
   B.ok && Nat.blt 0 B.n && Nat.ble B.n (F.degree + 1) &&
     Nat.blt (Nat.mul nu B.bd) (Nat.mul den β)⟩

/-- Packed `Format.add` (exact on the grid). -/
def padd (F : Format) (A B : PM) : PM :=
  let X := base F.bits
  let β := half F.bits
  ⟨nmax A.n B.n, Nat.sub (Nat.add A.p B.p) (bias β X (nmin A.n B.n)), Nat.add A.err B.err,
   Nat.add A.bd B.bd,
   A.ok && B.ok && Nat.ble (nmax A.n B.n) (F.degree + 1) && Nat.blt (Nat.add A.bd B.bd) β⟩

/-- Packed `constant 1`. -/
def pone (bits : ℕ) : PM := ⟨1, Nat.add (Nat.pow 2 bits) (half bits), 0, Nat.pow 2 bits, true⟩

/-- Packed `constant 0`. -/
def pzero (bits : ℕ) : PM := ⟨1, half bits, 0, 0, true⟩

/-- Packed `Format.pow`. -/
def ppow (F : Format) (x : PM) : ℕ → PM
  | 0 => pone F.bits
  | n + 1 => pmul F (ppow F x n) x

/-- Pack integer numerators. -/
def packL (X β : ℕ) : List ℤ → ℕ
  | [] => 0
  | c :: cs => Nat.add (Int.toNat (c + (β : ℤ))) (Nat.mul X (packL X β cs))

/-- Largest absolute value. -/
def maxAbs : List ℤ → ℕ
  | [] => 0
  | c :: cs => nmax c.natAbs (maxAbs cs)

/-- Packed form of integer numerators (valid when they fit the digits). -/
def PM.pack (bits : ℕ) (m : IModel) : PM :=
  ⟨m.coeffs.length, packL (base bits) (half bits) m.coeffs, m.err.toNat, maxAbs m.coeffs,
   Nat.blt (maxAbs m.coeffs) (half bits) && !isNeg m.err⟩

/-- Packed inputs. -/
structure PIn where
  /-- Packed `u`. -/
  u : PM
  /-- Packed `z`. -/
  z : PM
  /-- Packed `cos`. -/
  cos : PM
  /-- Packed `sin`. -/
  sin : PM

/-- Pack integer inputs. -/
def PIn.pack (bits : ℕ) (ia : IInputs) : PIn :=
  ⟨.pack bits ia.u, .pack bits ia.z, .pack bits ia.cos, .pack bits ia.sin⟩

/-- Packed monomial, nested as in `term`. -/
def pmono (F : Format) (pa : PIn) (a b c d : ℕ) : PM :=
  pmul F (pmul F (pmul F (ppow F pa.u a) (ppow F pa.z b)) (ppow F pa.cos c)) (ppow F pa.sin d)

/-! ## The shared monomial table -/

/-- The `n` powers `cur, cur · x, (cur · x) · x, …`, each formed from its predecessor. -/
def powsFrom (F : Format) (x : PM) : PM → ℕ → List PM
  | _, 0 => []
  | cur, n + 1 => cur :: powsFrom F x (pmul F cur x) n

/-- Entry `n` of a list, if any. -/
def getO {α : Type} : List α → ℕ → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, n + 1 => getO l n

/-- Monomials indexed by the exponents `(a, b, c, d)`. -/
abbrev Table := List (List (List (List PM)))

/-- All monomials with exponents below `n`, as a lazily evaluated nested list: each power and
each partial product `u^a z^b`, `u^a z^b c^c` is one shared term, formed once when the kernel
first needs it. -/
def table (F : Format) (pa : PIn) (n : ℕ) : Table :=
  let pz := powsFrom F pa.z (pone F.bits) n
  let pc := powsFrom F pa.cos (pone F.bits) n
  let ps := powsFrom F pa.sin (pone F.bits) n
  (powsFrom F pa.u (pone F.bits) n).map fun pu => pz.map fun pb =>
    let m2 := pmul F pu pb
    pc.map fun pcc =>
      let m3 := pmul F m2 pcc
      ps.map fun pss => pmul F m3 pss

/-- Table lookup of a monomial. -/
def look (T : Table) (a b c d : ℕ) : Option PM :=
  (getO T a).bind fun r => (getO r b).bind fun r => (getO r c).bind fun r => getO r d

/-- A monomial from the table, or computed directly when it lies outside the table. -/
def pmonoT (F : Format) (pa : PIn) (T : Table) (m : Tm) : PM :=
  match look T m.a m.b m.c m.d with
  | some v => v
  | none => pmono F pa m.a m.b m.c m.d

/-- Packed `poly` with monomials from the table. -/
def ppolyT (F : Format) (pa : PIn) (T : Table) : SP → PM
  | [] => pzero F.bits
  | m :: ms => padd F (pscale F m.q (pmonoT F pa T m)) (ppolyT F pa T ms)

/-- Offset digit `β + c · D` of a rational `c` on the grid `1 / D`, with its range check. -/
def qdig (β D : ℕ) (c : ℚ) : ℕ × Bool :=
  let s := Nat.div D c.den
  match c.num with
  | Int.ofNat n => (Nat.add β (Nat.mul n s), Nat.blt (Nat.mul n s) β)
  | Int.negSucc n => (Nat.sub β (Nat.mul (Nat.succ n) s), Nat.ble (Nat.mul (Nat.succ n) s) β)

/-- Packed offset digits of rational coefficients on the grid `1 / D`, and whether all of them
lie on the grid and in the digit range. -/
def packQ (X β D : ℕ) : List ℚ → ℕ × Bool
  | [] => (0, true)
  | c :: cs =>
    let d := qdig β D c
    let t := packQ X β D cs
    (Nat.add d.1 (Nat.mul X t.1), d.2 && Nat.beq (Nat.mod D c.den) 0 && t.2)

/-- Numerator on the grid `1 / D` of a nonnegative rational, if it lies on the grid. -/
def qerr (D : ℕ) (r : ℚ) : Option ℕ :=
  match r.num with
  | Int.ofNat n => bif Nat.beq (Nat.mod D r.den) 0 then some (Nat.mul n (Nat.div D r.den)) else none
  | Int.negSucc _ => none

/-- `out` is the model read back from `v`: compared on packed numerators, without rational
arithmetic on the computed side. -/
def outBEq (bits : ℕ) (v : PM) (out : Model) : Bool :=
  let r := packQ (base bits) (half bits) (Nat.pow 2 bits) out.poly
  r.2 && Nat.beq out.poly.length v.n && Nat.beq r.1 v.p &&
    match qerr (Nat.pow 2 bits) out.radius with
    | some e => Nat.beq e v.err
    | none => false

/-- Check the published suffix models `outs` (first the whole polynomial, then the suffixes
after `k`, `2k`, … terms) and return the packed form of the first one. -/
def run (F : Format) (pa : PIn) (T : Table) (k : ℕ) : SP → List Model → Option PM
  | p, [] =>
    match p with
    | [] => some (pzero F.bits)
    | _ :: _ => none
  | p, out :: rest =>
    match run F pa T k (p.drop k) rest with
    | none => none
    | some tail =>
      let v := padd F (ppolyT F pa T (p.take k)) tail
      bif v.ok && outBEq F.bits v out then some v else none

/-- Size of the monomial table (exponents below it come from the table). -/
def tableSize : ℕ := 64

/-- **The checker.** One kernel evaluation for a whole sparse polynomial. -/
def check (F : Format) (a : Inputs) (k : ℕ) (p : SP) (outs : List Model) : Bool :=
  let ia := IInputs.ofInputs F.bits a
  let pa := PIn.pack F.bits ia
  inputsBEq F.bits ia a && (run F pa (table F pa tableSize) k p outs).isSome

/-- `run` on every polynomial of a list (with its published suffix models), all with the same
monomial table. -/
def runAll (F : Format) (pa : PIn) (T : Table) (k : ℕ) : List (SP × List Model) → Bool
  | [] => true
  | e :: es => (run F pa T k e.1 e.2).isSome && runAll F pa T k es

/-- **The shared checker.** One kernel evaluation for a list of sparse polynomials on the same
inputs: one table of monomials serves all of them, so a monomial common to several
polynomials is formed once. -/
def checkMany (F : Format) (a : Inputs) (k : ℕ) (ps : List (SP × List Model)) : Bool :=
  let ia := IInputs.ofInputs F.bits a
  let pa := PIn.pack F.bits ia
  inputsBEq F.bits ia a && runAll F pa (table F pa tableSize) k ps

/-! ## Soundness of the packed evaluator

Digit arithmetic first, then one exactness lemma per packed operation (`Good`), then the
table, `run` and `check`. -/

theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
theorem nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem nat_land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem nat_pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl

/-- Value of a digit list in base `X` (constant digit first). -/
def val (X : ℕ) : List ℕ → ℕ
  | [] => 0
  | e :: es => e + X * val X es

theorem length_dig (X : ℕ) : ∀ n p, (dig X n p).length = n
  | 0, _ => rfl
  | n + 1, p => by simp [dig, length_dig X n]

theorem dig_lt {X : ℕ} (hX : 0 < X) : ∀ n p, ∀ e ∈ dig X n p, e < X
  | 0, _ => by simp [dig]
  | n + 1, p => by
    intro e he
    simp only [dig, List.mem_cons] at he
    rcases he with rfl | he
    · exact Nat.mod_lt _ hX
    · exact dig_lt hX n _ e he

theorem dig_val {X : ℕ} : ∀ es : List ℕ, (∀ e ∈ es, e < X) → dig X es.length (val X es) = es
  | [], _ => rfl
  | e :: es, h => by
    have he : e < X := h e (by simp)
    have hX : 0 < X := by omega
    simp only [List.length_cons, dig, val, nat_mod_eq, nat_div_eq]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he, Nat.add_mul_div_left _ _ hX,
      Nat.div_eq_of_lt he, Nat.zero_add, dig_val es (fun x hx => h x (by simp [hx]))]

theorem val_dig {X : ℕ} (hX : 0 < X) : ∀ (n p : ℕ), p < X ^ n → val X (dig X n p) = p
  | 0, p, h => by simp only [pow_zero, Nat.lt_one_iff] at h; simp [dig, val, h]
  | n + 1, p, h => by
    simp only [dig, val, nat_mod_eq, nat_div_eq]
    rw [val_dig hX n (p / X) (by rw [Nat.div_lt_iff_lt_mul hX]; rwa [pow_succ] at h)]
    exact Nat.mod_add_div p X

theorem val_lt {X : ℕ} : ∀ es : List ℕ, (∀ e ∈ es, e < X) → val X es < X ^ es.length
  | [], _ => by simp [val]
  | e :: es, h => by
    have he : e < X := h e (by simp)
    have ih := val_lt es (fun x hx => h x (by simp [hx]))
    simp only [val, List.length_cons, pow_succ]
    have : X * val X es + X ≤ X * X ^ es.length := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ih
    nlinarith

theorem val_take_drop (X : ℕ) : ∀ (j : ℕ) (es : List ℕ),
    val X es = val X (es.take j) + X ^ j * val X (es.drop j)
  | 0, es => by simp [val]
  | _ + 1, [] => by simp [val]
  | j + 1, e :: es => by
    simp only [List.take_succ_cons, List.drop_succ_cons, val, pow_succ]
    rw [val_take_drop X j es]; ring

theorem val_take_lt {X : ℕ} (hX : 0 < X) (j : ℕ) (es : List ℕ) (h : ∀ e ∈ es, e < X) :
    val X (es.take j) < X ^ j :=
  calc val X (es.take j) < X ^ (es.take j).length :=
        val_lt _ (fun x hx => h x (List.mem_of_mem_take hx))
    _ ≤ X ^ j := Nat.pow_le_pow_right hX (List.length_take_le _ _)

theorem val_mod_pow {X : ℕ} (hX : 0 < X) (j : ℕ) (es : List ℕ) (h : ∀ e ∈ es, e < X) :
    val X es % X ^ j = val X (es.take j) := by
  rw [val_take_drop X j es, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (val_take_lt hX j es h)]

theorem val_div_pow {X : ℕ} (hX : 0 < X) (j : ℕ) (es : List ℕ) (h : ∀ e ∈ es, e < X) :
    val X es / X ^ j = val X (es.drop j) := by
  rw [val_take_drop X j es, Nat.add_mul_div_left _ _ (Nat.pow_pos hX),
    Nat.div_eq_of_lt (val_take_lt hX j es h), Nat.zero_add]

theorem val_map_add (X : ℕ) (f g : ℕ → ℕ) : ∀ es : List ℕ,
    val X (es.map f) + val X (es.map g) = val X (es.map fun e => f e + g e)
  | [] => rfl
  | e :: es => by simp only [List.map_cons, val]; rw [← val_map_add X f g es]; ring

theorem val_map_mul (X c : ℕ) (f : ℕ → ℕ) : ∀ es : List ℕ,
    c * val X (es.map f) = val X (es.map fun e => c * f e)
  | [] => by simp [val]
  | e :: es => by simp only [List.map_cons, val]; rw [← val_map_mul X c f es]; ring

theorem val_map_sub (X : ℕ) (f g : ℕ → ℕ) (es : List ℕ) (h : ∀ e ∈ es, g e ≤ f e) :
    val X (es.map f) - val X (es.map g) = val X (es.map fun e => f e - g e) := by
  have := val_map_add X (fun e => f e - g e) g es
  rw [List.map_congr_left (l := es) (f := fun e => f e - g e + g e) (g := f)
    (fun e he => Nat.sub_add_cancel (h e he))] at this
  omega

theorem bias_eq (m X : ℕ) (es : List ℕ) : bias m X es.length = val X (es.map fun _ => m) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [List.length_cons, bias, val, List.map_cons, nat_add_eq,
      nat_mul_eq, ih]

theorem land_cons {W a b A B : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) :
    (a + 2 ^ W * A) &&& (b + 2 ^ W * B) = (a &&& b) + 2 ^ W * (A &&& B) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.add_comm a, Nat.add_comm b, Nat.add_comm (a &&& b), Nat.testBit_and,
    Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ hb)]
  split <;> simp [Nat.testBit_and]

theorem val_land (W : ℕ) (f g : ℕ → ℕ) : ∀ es : List ℕ, (∀ e ∈ es, f e < 2 ^ W) →
    (∀ e ∈ es, g e < 2 ^ W) →
    val (2 ^ W) (es.map f) &&& val (2 ^ W) (es.map g) = val (2 ^ W) (es.map fun e => f e &&& g e)
  | [], _, _ => by simp [val]
  | e :: es, hf, hg => by
    simp only [List.map_cons, val]
    rw [land_cons (hf e (by simp)) (hg e (by simp)),
      val_land W f g es (fun x hx => hf x (by simp [hx])) (fun x hx => hg x (by simp [hx]))]

theorem val_mod_pred {X : ℕ} (hX : 1 ≤ X) : ∀ es : List ℕ, val X es % (X - 1) = es.sum % (X - 1)
  | [] => rfl
  | e :: es => by
    have ih := val_mod_pred hX es
    obtain ⟨Y, rfl⟩ : ∃ Y, X = Y + 1 := ⟨X - 1, by omega⟩
    simp only [val, List.sum_cons, Nat.add_sub_cancel] at ih ⊢
    rw [show e + (Y + 1) * val (Y + 1) es = Y * val (Y + 1) es + (e + val (Y + 1) es) by ring,
      Nat.mul_add_mod, Nat.add_mod, ih, ← Nat.add_mod]

theorem ndist_eq (a b : ℕ) : ndist a b = (a - b) + (b - a) := rfl

/-- **Masked absolute sum.** -/
theorem absSum_eq (j : ℕ) (es : List ℕ) (h : ∀ e ∈ es, e < 2 ^ (j + 1))
    (hs : (es.map fun e => ndist e (2 ^ j)).sum < 2 ^ (j + 1) - 1) :
    absSum (2 ^ (j + 1)) (2 ^ j) es.length (val (2 ^ (j + 1)) es) =
      (es.map fun e => ndist e (2 ^ j)).sum := by
  set β := 2 ^ j with hβ
  set X := 2 ^ (j + 1) with hXd
  have hβ0 : 0 < β := Nat.two_pow_pos j
  have hX : X = 2 * β := by rw [hXd, hβ, pow_succ, Nat.mul_comm]
  have hdiv : ∀ e ∈ es, e / β ≤ 1 := fun e he => by
    have := h e he; rw [hX] at this
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hβ0).2 (by omega))
  have hcase : ∀ e ∈ es, (e / β = 0 ∧ e % β = e ∧ e < β) ∨ (e / β = 1 ∧ e % β = e - β ∧ β ≤ e) :=
    fun e he => by
      have hlt := h e he; rw [hX] at hlt
      by_cases hc : e < β
      · exact Or.inl ⟨Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc, hc⟩
      · refine Or.inr ⟨?_, ?_, by omega⟩
        · exact Nat.div_eq_of_lt_le (by omega) (by omega)
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hid : val X es = val X (es.map fun e => e) := by simp
  -- low
  have hlow : val X es &&& bias (β - 1) X es.length = val X (es.map fun e => e % β) := by
    rw [bias_eq, hid, hXd, val_land (j + 1) _ _ es (fun e he => h e he)
      (fun e he => by rw [← hXd, hX]; omega)]
    congr 1
    apply List.map_congr_left; intro e _
    rw [hβ, Nat.and_two_pow_sub_one_eq_mod]
  have hpos : (val X es - val X (es.map fun e => e % β)) / β = val X (es.map fun e => e / β) := by
    rw [hid, val_map_sub X _ _ es (fun e _ => Nat.mod_le e β)]
    rw [List.map_congr_left (l := es) (g := fun e => β * (e / β))
      (fun e _ => by have := Nat.div_add_mod e β; omega), ← val_map_mul,
      Nat.mul_div_cancel_left _ hβ0]
  have hneg : bias 1 X es.length - val X (es.map fun e => e / β) =
      val X (es.map fun e => 1 - e / β) := by
    rw [bias_eq, val_map_sub X _ _ es (fun e he => hdiv e he)]
  have hlowNeg : val X (es.map fun e => e % β) &&& (val X (es.map fun e => 1 - e / β) * (β - 1)) =
      val X (es.map fun e => (1 - e / β) * (e % β)) := by
    rw [Nat.mul_comm, val_map_mul, hXd, val_land (j + 1) _ _ es
      (fun e _ => by rw [← hXd, hX]; have := Nat.mod_lt e hβ0; omega)
      (fun e he => by
        rw [← hXd, hX]
        rcases hcase e he with ⟨hd, -, -⟩ | ⟨hd, -, -⟩ <;> rw [hd] <;> omega)]
    congr 1
    apply List.map_congr_left; intro e he
    rcases hcase e he with ⟨h0, -, -⟩ | ⟨h1, -, -⟩
    · rw [h0, Nat.sub_zero, Nat.mul_one, Nat.one_mul, hβ, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_mod]
    · rw [h1]; simp
  have hsum : (val X (es.map fun e => e % β) - val X (es.map fun e => (1 - e / β) * (e % β))) +
      (val X (es.map fun e => 1 - e / β) * β - val X (es.map fun e => (1 - e / β) * (e % β))) =
      val X (es.map fun e => ndist e β) := by
    rw [val_map_sub X _ _ es (fun e he => by
        rcases hcase e he with ⟨hd, -, -⟩ | ⟨hd, -, -⟩ <;> rw [hd] <;> simp),
      Nat.mul_comm, val_map_mul, val_map_sub X _ _ es (fun e he => by
        rcases hcase e he with ⟨hd, hm, hlt⟩ | ⟨hd, hm, hge⟩ <;> rw [hd, hm] <;> simp; omega),
      val_map_add]
    congr 1
    apply List.map_congr_left; intro e he
    rcases hcase e he with ⟨h0, hm, hlt⟩ | ⟨h1, hm, hge⟩
    · rw [h0, hm, ndist_eq]; simp; omega
    · rw [h1, hm, ndist_eq]; simp; omega
  unfold absSum
  simp only [nat_land_eq, nat_sub_eq, nat_div_eq, nat_mul_eq, nat_add_eq, nat_mod_eq]
  rw [hlow, hpos, hneg, hlowNeg, hsum, val_mod_pred (by rw [hX]; omega),
    Nat.mod_eq_of_lt hs]

theorem nmin_eq (a b : ℕ) : nmin a b = min a b := by
  unfold nmin
  by_cases hab : a ≤ b
  · rw [Nat.ble_eq_true_of_le hab, Bool.cond_true, min_eq_left hab]
  · rw [Bool.eq_false_iff.2 (fun h => hab (Nat.le_of_ble_eq_true h)), Bool.cond_false,
      min_eq_right (by omega)]

theorem nmax_eq (a b : ℕ) : nmax a b = max a b := by
  unfold nmax
  by_cases hab : a ≤ b
  · rw [Nat.ble_eq_true_of_le hab, Bool.cond_true, max_eq_right hab]
  · rw [Bool.eq_false_iff.2 (fun h => hab (Nat.le_of_ble_eq_true h)), Bool.cond_false,
      max_eq_left (by omega)]

/-- **Masked rounding.** -/
theorem fitS_eq (j s k : ℕ) (hs : s ≤ j) (es : List ℕ) (h : ∀ e ∈ es, e < 2 ^ (j + 1))
    (hk : k * 2 ^ s < 2 ^ (j + 1) - 1)
    (ht : ((es.drop k).map fun e => ndist e (2 ^ j)).sum < 2 ^ (j + 1) - 1) :
    fitS (2 ^ s) (2 ^ j) (2 ^ (j + 1)) k es.length (val (2 ^ (j + 1)) es) =
      (val (2 ^ (j + 1)) ((es.take k).map fun e => e / 2 ^ s + (2 ^ j - 2 ^ j / 2 ^ s)),
       ((es.take k).map fun e => e % 2 ^ s).sum +
         ((es.drop k).map fun e => ndist e (2 ^ j)).sum) := by
  set X := 2 ^ (j + 1) with hXd
  set S := 2 ^ s with hSd
  set β := 2 ^ j with hβ
  have hX0 : 0 < X := Nat.two_pow_pos _
  have hS0 : 0 < S := Nat.two_pow_pos _
  have hSX : S ≤ X := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hkk : min k es.length = (es.take k).length := by simp
  have htk : ∀ e ∈ es.take k, e < X := fun e he => h e (List.mem_of_mem_take he)
  have htake : es.take (min k es.length) = es.take k := by
    rcases le_total k es.length with hle | hle
    · rw [min_eq_left hle]
    · rw [min_eq_right hle, List.take_length, List.take_of_length_le hle]
  have hdrop : es.drop (min k es.length) = es.drop k := by
    rcases le_total k es.length with hle | hle
    · rw [min_eq_left hle]
    · rw [min_eq_right hle, List.drop_length, List.drop_eq_nil_of_le hle]
  have hK : val X es % X ^ min k es.length = val X (es.take k) := by
    rw [val_mod_pow hX0 _ es h, htake]
  have hKl : val X (es.take k) &&& bias (S - 1) X (min k es.length) =
      val X ((es.take k).map fun e => e % S) := by
    have hid : val X (es.take k) = val X ((es.take k).map fun e => e) := by simp
    rw [hkk, bias_eq, hid, hXd, val_land (j + 1) _ _ _ htk (fun e _ => by omega)]
    congr 1; apply List.map_congr_left; intro e _
    rw [hSd, Nat.and_two_pow_sub_one_eq_mod]
  have hout : (val X (es.take k) - val X ((es.take k).map fun e => e % S)) / S =
      val X ((es.take k).map fun e => e / S) := by
    have hid : val X (es.take k) = val X ((es.take k).map fun e => e) := by simp
    rw [hid, val_map_sub X _ _ _ (fun e _ => Nat.mod_le e S),
      List.map_congr_left (l := es.take k) (g := fun e => S * (e / S))
      (fun e _ => by have := Nat.div_add_mod e S; omega), ← val_map_mul,
      Nat.mul_div_cancel_left _ hS0]
  have hsum : ((es.take k).map fun e => e % S).sum < X - 1 := by
    calc ((es.take k).map fun e => e % S).sum ≤ ((es.take k).map fun _ => S).sum :=
          List.sum_le_sum (fun e _ => (Nat.mod_lt e hS0).le)
      _ = (es.take k).length * S := by simp
      _ ≤ k * S := Nat.mul_le_mul_right _ (List.length_take_le _ _)
      _ < X - 1 := hk
  unfold fitS
  simp only [nat_land_eq, nat_sub_eq, nat_div_eq, nat_add_eq, nat_mod_eq, nat_pow_eq, nmin_eq]
  rw [hK, hKl, hout, val_div_pow hX0 _ es h, hdrop, hkk, bias_eq, val_map_add,
    val_mod_pred (by omega), Nat.mod_eq_of_lt hsum]
  have hl : es.length - (es.take k).length = (es.drop k).length := by
    rw [List.length_drop, List.length_take]; omega
  rw [hl, hXd, hβ, absSum_eq j _ (fun e he => h e (List.mem_of_mem_drop he)) ht]

/-- Signed value of an integer coefficient list in base `X`. -/
def valZ (X : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: cs => c + X * valZ X cs

theorem valZ_zadd (X : ℤ) : ∀ A B : List ℤ, valZ X (zadd A B) = valZ X A + valZ X B
  | [], B => by simp [zadd, valZ]
  | a :: A, [] => by simp [zadd, valZ]
  | a :: A, b :: B => by simp only [zadd, valZ, Int.add_def, valZ_zadd X A B]; ring

theorem valZ_zscale (X c : ℤ) : ∀ B : List ℤ, valZ X (zscale c B) = c * valZ X B
  | [] => by simp [zscale, valZ]
  | b :: B => by simp only [zscale, valZ, Int.mul_def, valZ_zscale X c B]; ring

theorem valZ_zmul (X : ℤ) : ∀ A B : List ℤ, valZ X (zmul A B) = valZ X A * valZ X B
  | [], B => by simp [zmul, valZ]
  | a :: A, B => by
    simp only [zmul, valZ_zadd, valZ_zscale, valZ, valZ_zmul X A B]; ring

theorem length_zadd : ∀ A B : List ℤ, (zadd A B).length = max A.length B.length
  | [], B => by simp [zadd]
  | a :: A, [] => by simp [zadd]
  | a :: A, b :: B => by simp [zadd, length_zadd A B, Nat.succ_max_succ]

theorem length_zscale (c : ℤ) (B : List ℤ) : (zscale c B).length = B.length := by
  induction B <;> simp_all [zscale]

theorem length_zmul : ∀ A B : List ℤ, A ≠ [] → B ≠ [] →
    (zmul A B).length = A.length + B.length - 1
  | [a], B, _, hB => by
    cases B with
    | nil => exact absurd rfl hB
    | cons b B => simp [zmul, length_zadd, length_zscale]
  | a :: a' :: A, B, _, hB => by
    have ih := length_zmul (a' :: A) B (by simp) hB
    have hl : B.length ≥ 1 := by cases B <;> simp_all
    simp only [zmul] at ih ⊢
    rw [length_zadd, length_zscale, List.length_cons, ih]
    simp; omega

theorem zabs1_nonneg : ∀ L : List ℤ, 0 ≤ zabs1 L
  | [] => le_refl _
  | a :: L => by
    simp only [zabs1, Int.add_def, zabs, Int.ofNat_eq_natCast]
    have := zabs1_nonneg L; positivity

theorem abs_le_zabs1 : ∀ {c : ℤ} {L : List ℤ}, c ∈ L → |c| ≤ zabs1 L
  | c, [], h => by simp at h
  | c, a :: L, h => by
    have h0 : 0 ≤ zabs1 L := zabs1_nonneg L
    simp only [List.mem_cons] at h
    simp only [zabs1, Int.add_def, zabs, Int.ofNat_eq_natCast, Int.natCast_natAbs]
    rcases h with rfl | h
    · linarith
    · have := abs_le_zabs1 h; linarith [abs_nonneg a]

theorem zabs1_zadd : ∀ A B : List ℤ, zabs1 (zadd A B) ≤ zabs1 A + zabs1 B
  | [], B => by simp [zadd, zabs1]
  | a :: A, [] => by simp [zadd, zabs1]
  | a :: A, b :: B => by
    have := zabs1_zadd A B
    simp only [zadd, zabs1, Int.add_def, zabs, Int.ofNat_eq_natCast, Int.natCast_natAbs] at this ⊢
    linarith [abs_add_le a b]

theorem zabs1_zscale (c : ℤ) : ∀ B : List ℤ, zabs1 (zscale c B) = |c| * zabs1 B
  | [] => by simp [zscale, zabs1]
  | b :: B => by
    have := zabs1_zscale c B
    simp only [zscale, zabs1, Int.add_def, Int.mul_def, zabs, Int.ofNat_eq_natCast,
      Int.natCast_natAbs, abs_mul] at this ⊢
    rw [this]; ring

theorem zabs1_zmul : ∀ A B : List ℤ, zabs1 (zmul A B) ≤ zabs1 A * zabs1 B
  | [], B => by simp [zmul, zabs1]
  | a :: A, B => by
    have ih := zabs1_zmul A B
    have h1 := zabs1_zadd (zscale a B) (0 :: zmul A B)
    simp only [zmul]
    simp only [zabs1, zabs1_zscale, zabs, Int.add_def, Int.ofNat_eq_natCast,
      Int.natCast_natAbs, abs_zero, zero_add] at h1 ⊢
    nlinarith [zabs1_nonneg B]

theorem abs_zadd_le {A B : List ℤ} {bA bB : ℤ} (hA : ∀ a ∈ A, |a| ≤ bA)
    (hB : ∀ b ∈ B, |b| ≤ bB) (h0A : 0 ≤ bA) (h0B : 0 ≤ bB) : ∀ c ∈ zadd A B, |c| ≤ bA + bB := by
  induction A generalizing B with
  | nil => intro c hc; simp only [zadd] at hc; linarith [hB c hc]
  | cons a A ih =>
    cases B with
    | nil => intro c hc; simp only [zadd] at hc; linarith [hA c hc]
    | cons b B =>
      intro c hc
      simp only [zadd, List.mem_cons, Int.add_def] at hc
      rcases hc with rfl | hc
      · exact (abs_add_le _ _).trans (add_le_add (hA a (by simp)) (hB b (by simp)))
      · exact ih (fun x hx => hA x (by simp [hx])) (fun x hx => hB x (by simp [hx])) c hc

/-- Offset encoding of integer coefficients as digits. -/
def enc (β : ℕ) (C : List ℤ) : List ℕ := C.map fun (c : ℤ) => (c + (β : ℤ)).toNat

theorem ub_enc {β : ℕ} {C : List ℤ} (h : ∀ c ∈ C, -(β : ℤ) ≤ c) : ub β (enc β C) = C := by
  simp only [ub, enc, List.map_map]
  conv_rhs => rw [← List.map_id C]
  apply List.map_congr_left; intro c hc
  simp only [Function.comp_apply, id]
  rw [Int.toNat_of_nonneg (by linarith [h c hc])]; ring

theorem enc_lt {β : ℕ} (hβ : 0 < β) {C : List ℤ} (h : ∀ c ∈ C, c < β) :
    ∀ e ∈ enc β C, e < 2 * β := by
  intro e he
  simp only [enc, List.mem_map] at he
  obtain ⟨c, hc, rfl⟩ := he
  have := h c hc
  omega

theorem valZ_enc (X β : ℕ) : ∀ C : List ℤ, (∀ c ∈ C, -(β : ℤ) ≤ c) →
    (val X (enc β C) : ℤ) = valZ X C + bias β X C.length
  | [], _ => by simp [enc, val, valZ, bias]
  | c :: C, h => by
    have ih := valZ_enc X β C (fun x hx => h x (by simp [hx]))
    simp only [enc, List.map_cons, val, valZ, List.length_cons, bias, nat_add_eq,
      nat_mul_eq] at ih ⊢
    push_cast
    rw [Int.toNat_of_nonneg (by linarith [h c (by simp)]), ih]; ring

theorem valZ_ub (X β : ℕ) : ∀ es : List ℕ,
    valZ X (ub β es) = (val X es : ℤ) - bias β X es.length
  | [] => by simp [ub, val, valZ, bias]
  | e :: es => by
    have ih := valZ_ub X β es
    simp only [ub, List.map_cons, val, valZ, List.length_cons, bias, nat_add_eq,
      nat_mul_eq] at ih ⊢
    rw [ih]; push_cast; ring

/-- **Uniqueness of the offset digits.** A natural number with the signed value of a list of
small integers holds exactly their offset digits. -/
theorem dig_of_valZ {j : ℕ} {C : List ℤ} {p : ℕ}
    (hC : ∀ c ∈ C, -(2 ^ j : ℤ) ≤ c ∧ c < 2 ^ j)
    (hp : (p : ℤ) = valZ (2 ^ (j + 1) : ℕ) C + bias (2 ^ j) (2 ^ (j + 1)) C.length) :
    p < (2 ^ (j + 1)) ^ C.length ∧ ub (2 ^ j) (dig (2 ^ (j + 1)) C.length p) = C ∧
      dig (2 ^ (j + 1)) C.length p = enc (2 ^ j) C := by
  have h1 : ∀ c ∈ C, -((2 ^ j : ℕ) : ℤ) ≤ c := fun c hc => by push_cast; exact (hC c hc).1
  have h2 : ∀ c ∈ C, c < ((2 ^ j : ℕ) : ℤ) := fun c hc => by push_cast; exact (hC c hc).2
  have hv := valZ_enc (2 ^ (j + 1)) (2 ^ j) C h1
  have hpv : p = val (2 ^ (j + 1)) (enc (2 ^ j) C) := by
    have : ((p : ℕ) : ℤ) = (val (2 ^ (j + 1)) (enc (2 ^ j) C) : ℕ) := by rw [hv, hp]
    exact_mod_cast this
  have hlt : ∀ e ∈ enc (2 ^ j) C, e < 2 ^ (j + 1) := fun e he => by
    have := enc_lt (Nat.two_pow_pos j) h2 e he; rw [pow_succ]; omega
  have hlen : (enc (2 ^ j) C).length = C.length := by simp [enc]
  have hd : dig (2 ^ (j + 1)) C.length p = enc (2 ^ j) C := by
    rw [hpv, ← hlen, dig_val _ hlt]
  refine ⟨?_, by rw [hd, ub_enc h1], hd⟩
  rw [hpv, ← hlen]; exact val_lt _ hlt

/-- Ceiling division of a natural number. -/
theorem neg_ediv_neg (n d : ℕ) (hd : 0 < d) :
    -((-(n : ℤ)) / (d : ℤ)) = (((n + (d - 1)) / d : ℕ) : ℤ) := by
  have h := Nat.div_add_mod (n + (d - 1)) d
  have hm := Nat.mod_lt (n + (d - 1)) hd
  generalize (n + (d - 1)) / d = Q at h
  generalize (n + (d - 1)) % d = R at h hm
  have h1 : n ≤ d * Q := by omega
  have h2 : d * Q < n + d := by omega
  have h1' : (n : ℤ) ≤ d * Q := by exact_mod_cast h1
  have h2' : (d : ℤ) * Q < n + d := by exact_mod_cast h2
  have key := (Int.ediv_emod_unique (a := -(n : ℤ)) (b := d)
    (r := d * (Q : ℤ) - n) (q := -(Q : ℤ)) (by exact_mod_cast hd)).2
    ⟨by ring, by linarith, by linarith⟩
  rw [key.1, neg_neg]

/-- `m` reads back exactly to the integer model `a` whenever its validity flag is set. -/
def Good (bits : ℕ) (m : PM) (a : IModel) : Prop :=
  m.ok = true → m.p < base bits ^ m.n ∧ m.toI bits = a ∧ ∀ c ∈ a.coeffs, |c| ≤ (m.bd : ℤ)

theorem base_eq (bits : ℕ) : base bits = 2 ^ (2 * bits + 95 + 1) := rfl

theorem half_eq (bits : ℕ) : half bits = 2 ^ (2 * bits + 95) := rfl

theorem ndist_cast (e β : ℕ) : ((ndist e β : ℕ) : ℤ) = |(e : ℤ) - β| := by
  rw [ndist_eq]
  rcases le_total e β with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, abs_of_nonpos (by omega), Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, abs_of_nonneg (by omega), Nat.cast_sub h]

theorem zabs_eq (a : ℤ) : zabs a = |a| := by
  rw [zabs, Int.ofNat_eq_natCast, Int.natCast_natAbs]

theorem zabs1_ub (β : ℕ) : ∀ es : List ℕ,
    zabs1 (ub β es) = (((es.map fun e => ndist e β).sum : ℕ) : ℤ)
  | [] => rfl
  | e :: es => by
    have ih := zabs1_ub β es
    simp only [ub, List.map_cons, zabs1, Int.add_def, zabs_eq, List.sum_cons, Nat.cast_add,
      ndist_cast] at ih ⊢
    rw [ih]

theorem mem_ub {β : ℕ} {es : List ℕ} {c : ℤ} (h : c ∈ ub β es) : ∃ e ∈ es, c = (e : ℤ) - β := by
  simp only [ub, List.mem_map] at h
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e, he, rfl⟩

theorem sum_ndist_le {β bd : ℕ} {es : List ℕ} (h : ∀ c ∈ ub β es, |c| ≤ (bd : ℤ)) :
    (es.map fun e => ndist e β).sum ≤ es.length * bd := by
  have : ∀ e ∈ es, ndist e β ≤ bd := fun e he => by
    have h1 := h ((e : ℤ) - β) (by simp only [ub, List.mem_map]; exact ⟨e, he, rfl⟩)
    have h2 := ndist_cast e β
    omega
  calc (es.map fun e => ndist e β).sum ≤ (es.map fun _ => bd).sum :=
        List.sum_le_sum (fun e he => this e he)
    _ = es.length * bd := by simp

theorem ndist_enc (β : ℕ) (c : ℤ) (h : -(β : ℤ) ≤ c) : ndist (c + (β : ℤ)).toNat β = c.natAbs := by
  have := ndist_cast (c + (β : ℤ)).toNat β
  rw [Int.toNat_of_nonneg (by omega), add_sub_cancel_right, ← Int.natCast_natAbs] at this
  exact_mod_cast this

/-- `zloss` of offset digits, split at the kept count. -/
theorem zloss_enc {β S : ℕ} (hS : 0 < S) (hSβ : S ∣ β) : ∀ (k : ℕ) (C : List ℤ),
    (∀ c ∈ C, -(β : ℤ) ≤ c) →
    zloss (Int.ofNat S) k C = ((((enc β C).take k).map fun e => e % S).sum +
      (((enc β C).drop k).map fun e => ndist e β).sum : ℕ)
  | _, [], _ => by cases ‹ℕ› <;> simp [zloss, enc]
  | 0, c :: C, h => by
    have ih := zloss_enc hS hSβ 0 C (fun x hx => h x (by simp [hx]))
    simp only [zloss, enc, List.map_cons, List.take_zero, List.map_nil, List.sum_nil,
      List.drop_zero, List.sum_cons, Int.add_def, zabs_eq] at ih ⊢
    rw [ih, ndist_enc β c (h c (by simp)), ← Int.natCast_natAbs]; push_cast; ring
  | k + 1, c :: C, h => by
    have ih := zloss_enc hS hSβ k C (fun x hx => h x (by simp [hx]))
    have hc := h c (by simp)
    simp only [zloss, enc, List.map_cons, List.take_succ_cons, List.drop_succ_cons,
      List.sum_cons, Int.add_def, emod_eq, Int.ofNat_eq_natCast] at ih ⊢
    rw [ih]
    have : (((c + β).toNat : ℕ) : ℤ) % (S : ℤ) = c % S := by
      rw [Int.toNat_of_nonneg (by omega)]
      obtain ⟨t, ht⟩ := hSβ
      rw [ht]; push_cast; rw [Int.add_mul_emod_self_left]
    push_cast; rw [this]; ring

theorem abs_ediv_le {c M : ℤ} {S : ℕ} (hS : 0 < S) (h : |c| ≤ M) :
    |c / (S : ℤ)| ≤ M / (S : ℤ) + 1 := by
  have hS' : (0 : ℤ) < S := by exact_mod_cast hS
  have h1 := Int.ediv_mul_le c hS'.ne'
  have h2 := Int.lt_ediv_add_one_mul_self c hS'
  have h3 := Int.ediv_mul_le M hS'.ne'
  have h4 := Int.lt_ediv_add_one_mul_self M hS'
  rw [abs_le] at h ⊢
  constructor
  · by_contra hc
    rw [not_le] at hc
    have : (c / S + 1) * S ≤ (-(M / S) - 1) * S := by
      apply Int.mul_le_mul_of_nonneg_right (by omega) hS'.le
    nlinarith
  · have : c / (S : ℤ) ≤ M / S := Int.ediv_le_ediv hS' h.2
    omega

theorem length_ub (β : ℕ) (es : List ℕ) : (ub β es).length = es.length := by simp [ub]

theorem ub_cons (β e : ℕ) (es : List ℕ) : ub β (e :: es) = ((e : ℤ) - β) :: ub β es := rfl

theorem ub_ne_nil {β : ℕ} {es : List ℕ} (h : 0 < es.length) : ub β es ≠ [] := by
  cases es with
  | nil => simp at h
  | cons e es => simp [ub]

/-- Offset digit after rounding by `S`. -/
theorem floor_digit {β S : ℕ} (hS : 0 < S) (hSβ : S ∣ β) {c : ℤ} (hc : -(β : ℤ) ≤ c) :
    ((((c + (β : ℤ)).toNat / S + (β - β / S) : ℕ)) : ℤ) - β = c / (S : ℤ) := by
  obtain ⟨t, rfl⟩ := hSβ
  have hle : S * t / S ≤ S * t := Nat.div_le_self _ _
  rw [Nat.mul_div_cancel_left _ hS] at hle ⊢
  rw [Nat.cast_add, Nat.cast_sub hle, Int.natCast_div, Int.toNat_of_nonneg (by omega)]
  push_cast
  rw [Int.add_mul_ediv_left _ _ (by exact_mod_cast hS.ne')]
  ring

theorem mem_zfloor {T : ℤ} : ∀ {k : ℕ} {C : List ℤ} {c : ℤ}, c ∈ zfloor T k C → ∃ c' ∈ C, c = c' / T
  | 0, _, _, h => by simp [zfloor] at h
  | _ + 1, [], _, h => by simp [zfloor] at h
  | k + 1, a :: C, c, h => by
    simp only [zfloor, List.mem_cons, ediv_eq] at h
    rcases h with rfl | h
    · exact ⟨a, by simp, rfl⟩
    · obtain ⟨c', hc', rfl⟩ := mem_zfloor h
      exact ⟨c', by simp [hc'], rfl⟩

theorem length_zfloor (T : ℤ) : ∀ (k : ℕ) (C : List ℤ), (zfloor T k C).length = nmin C.length k
  | 0, C => by rw [nmin_eq]; simp [zfloor]
  | _ + 1, [] => by rw [nmin_eq]; simp [zfloor]
  | k + 1, a :: C => by
    have := length_zfloor T k C
    rw [nmin_eq] at this ⊢
    simp only [zfloor, List.length_cons, this]; omega

theorem ediv_range {j : ℕ} {S : ℕ} (hS : 0 < S) {c : ℤ} (h : -(2 ^ j : ℤ) ≤ c ∧ c < 2 ^ j) :
    -(2 ^ j : ℤ) ≤ c / S ∧ c / S < 2 ^ j := by
  have hS' : (1 : ℤ) ≤ S := by exact_mod_cast hS
  have h1 := Int.ediv_mul_le c (show (S : ℤ) ≠ 0 by omega)
  have h2 := Int.lt_ediv_add_one_mul_self c (show (0 : ℤ) < S by omega)
  have hp : (0 : ℤ) < 2 ^ j := by positivity
  constructor
  · by_contra hc
    rw [not_le] at hc
    have : (c / S + 1) * S ≤ (-(2 ^ j : ℤ)) * S :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    nlinarith
  · by_contra hc
    rw [not_lt] at hc
    have : (2 ^ j : ℤ) * S ≤ c / S * S := Int.mul_le_mul_of_nonneg_right hc (by omega)
    nlinarith

theorem take_enc_floor {j bits : ℕ} (hb : bits ≤ j) : ∀ (k : ℕ) (C : List ℤ),
    (∀ c ∈ C, -(2 ^ j : ℤ) ≤ c) →
    ((enc (2 ^ j) C).take k).map (fun e => e / 2 ^ bits + (2 ^ j - 2 ^ j / 2 ^ bits)) =
      enc (2 ^ j) (zfloor (2 ^ bits : ℕ) k C)
  | 0, C, _ => by simp [zfloor, enc]
  | _ + 1, [], _ => by simp [zfloor, enc]
  | k + 1, c :: C, h => by
    have ih := take_enc_floor hb k C (fun x hx => h x (by simp [hx]))
    have hc := h c (by simp)
    simp only [enc, List.map_cons, List.take_succ_cons, zfloor, ediv_eq] at ih ⊢
    rw [ih]
    congr 1
    have hd := floor_digit (β := 2 ^ j) (S := 2 ^ bits) (Nat.two_pow_pos _)
      (Nat.pow_dvd_pow 2 hb) (c := c) (by push_cast; exact hc)
    rw [← hd, sub_add_cancel, Int.toNat_natCast]

/-- The packed rounding of offset digits is the packed floor. -/
theorem fit_pack {j bits : ℕ} (hb : bits ≤ j) (k : ℕ) {C : List ℤ}
    (hC : ∀ c ∈ C, -(2 ^ j : ℤ) ≤ c ∧ c < 2 ^ j) :
    val (2 ^ (j + 1)) (((enc (2 ^ j) C).take k).map
        fun e => e / 2 ^ bits + (2 ^ j - 2 ^ j / 2 ^ bits)) < (2 ^ (j + 1)) ^ nmin C.length k ∧
    ub (2 ^ j) (dig (2 ^ (j + 1)) (nmin C.length k) (val (2 ^ (j + 1))
      (((enc (2 ^ j) C).take k).map fun e => e / 2 ^ bits + (2 ^ j - 2 ^ j / 2 ^ bits)))) =
      zfloor (2 ^ bits : ℕ) k C := by
  have hC' : ∀ c ∈ zfloor (2 ^ bits : ℕ) k C, -(2 ^ j : ℤ) ≤ c ∧ c < 2 ^ j := fun c hc => by
    obtain ⟨c', hc', rfl⟩ := mem_zfloor hc
    exact ediv_range (Nat.two_pow_pos bits) (hC c' hc')
  rw [take_enc_floor hb k C (fun c hc => (hC c hc).1), ← length_zfloor (2 ^ bits : ℕ) k C]
  have hv := valZ_enc (2 ^ (j + 1)) (2 ^ j) (zfloor (2 ^ bits : ℕ) k C)
    (fun c hc => by have := (hC' c hc).1; push_cast; exact this)
  obtain ⟨h1, h2, -⟩ := dig_of_valZ hC' (by exact_mod_cast hv)
  exact ⟨h1, h2⟩

/-- **Exact packed product.** -/
theorem pmul_good (F : Format) {A B : PM} {a b : IModel} (hA : Good F.bits A a)
    (hB : Good F.bits B b) : Good F.bits (pmul F A B) (imul F a b) := by
  intro hok
  obtain ⟨j, hj⟩ : ∃ j, 2 * F.bits + 95 = j := ⟨_, rfl⟩
  have hX : base F.bits = 2 ^ (j + 1) := by rw [← hj]; rfl
  have hβ : half F.bits = 2 ^ j := by rw [← hj]; rfl
  have hX0 : 0 < 2 ^ (j + 1) := Nat.two_pow_pos _
  have hβ0 : 0 < 2 ^ j := Nat.two_pow_pos _
  have hS0 : 0 < 2 ^ F.bits := Nat.two_pow_pos _
  have hSβ : 2 ^ F.bits ∣ 2 ^ j := Nat.pow_dvd_pow 2 (by omega)
  have hβX : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  simp only [pmul, Bool.and_eq_true, Nat.blt_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hAok, hBok⟩, hnA⟩, hnB⟩, hll⟩, hAbd⟩, hBbd⟩, hdeg⟩ := hok
  obtain ⟨hpA, rfl, hbA⟩ := hA hAok
  obtain ⟨hpB, rfl, hbB⟩ := hB hBok
  simp only [nat_mul_eq, nat_sub_eq, nat_pow_eq] at hAbd hBbd hdeg hll
  rw [hX] at hpA hpB hAbd hBbd hdeg hll
  rw [hβ] at hll
  simp only [PM.toI, hX, hβ] at hbA hbB ⊢
  -- digits of the factors
  set esA := dig (2 ^ (j + 1)) A.n A.p with hesA
  set esB := dig (2 ^ (j + 1)) B.n B.p with hesB
  have hvA : val (2 ^ (j + 1)) esA = A.p := val_dig hX0 _ _ hpA
  have hvB : val (2 ^ (j + 1)) esB = B.p := val_dig hX0 _ _ hpB
  have hlA : esA.length = A.n := length_dig _ _ _
  have hlB : esB.length = B.n := length_dig _ _ _
  have hltA : ∀ e ∈ esA, e < 2 ^ (j + 1) := dig_lt hX0 _ _
  have hltB : ∀ e ∈ esB, e < 2 ^ (j + 1) := dig_lt hX0 _ _
  -- coefficient masses
  have hsA := sum_ndist_le hbA
  have hsB := sum_ndist_le hbB
  have hla : absSum (2 ^ (j + 1)) (2 ^ j) A.n A.p = (esA.map fun e => ndist e (2 ^ j)).sum := by
    have := absSum_eq j esA hltA (by rw [hlA] at hsA; omega)
    rwa [hlA, hvA] at this
  have hlb : absSum (2 ^ (j + 1)) (2 ^ j) B.n B.p = (esB.map fun e => ndist e (2 ^ j)).sum := by
    have := absSum_eq j esB hltB (by rw [hlB] at hsB; omega)
    rwa [hlB, hvB] at this
  set la := (esA.map fun e => ndist e (2 ^ j)).sum with hla'
  set lb := (esB.map fun e => ndist e (2 ^ j)).sum with hlb'
  rw [hla, hlb] at hll
  have hzA : zabs1 (ub (2 ^ j) esA) = la := zabs1_ub _ _
  have hzB : zabs1 (ub (2 ^ j) esB) = lb := zabs1_ub _ _
  -- the exact product
  set C := zmul (ub (2 ^ j) esA) (ub (2 ^ j) esB) with hC
  have hCb : ∀ c ∈ C, |c| ≤ ((la * lb : ℕ) : ℤ) := fun c hc => by
    have := zabs1_zmul (ub (2 ^ j) esA) (ub (2 ^ j) esB)
    rw [hzA, hzB] at this
    push_cast
    exact (abs_le_zabs1 hc).trans this
  have hCβ : ∀ c ∈ C, -((2 ^ j : ℕ) : ℤ) ≤ c ∧ c < ((2 ^ j : ℕ) : ℤ) := fun c hc => by
    have h1 := hCb c hc
    have h2 : ((la * lb : ℕ) : ℤ) < ((2 ^ j : ℕ) : ℤ) := by exact_mod_cast hll
    rw [abs_le] at h1; constructor <;> linarith
  have hlenC : C.length = A.n + B.n - 1 := by
    rw [hC, length_zmul _ _ (ub_ne_nil (by omega)) (ub_ne_nil (by omega))]
    rw [length_ub, length_ub, hlA, hlB]
  have hVA : (A.p : ℤ) = valZ ((2 ^ (j + 1) : ℕ) : ℤ) (ub (2 ^ j) esA) +
      bias (2 ^ j) (2 ^ (j + 1)) A.n := by
    rw [valZ_ub, hvA, hlA]; ring
  have hVB : (B.p : ℤ) = valZ ((2 ^ (j + 1) : ℕ) : ℤ) (ub (2 ^ j) esB) +
      bias (2 ^ j) (2 ^ (j + 1)) B.n := by
    rw [valZ_ub, hvB, hlB]; ring
  have hEnc := valZ_enc (2 ^ (j + 1)) (2 ^ j) C (fun c hc => (hCβ c hc).1)
  have hZ := valZ_zmul ((2 ^ (j + 1) : ℕ) : ℤ) (ub (2 ^ j) esA) (ub (2 ^ j) esB)
  set D := Nat.sub (Nat.add (Nat.add (Nat.mul A.p B.p)
      (Nat.mul (bias (2 ^ j) (2 ^ (j + 1)) A.n) (bias (2 ^ j) (2 ^ (j + 1)) B.n)))
      (bias (2 ^ j) (2 ^ (j + 1)) (Nat.sub (Nat.add A.n B.n) 1)))
      (Nat.add (Nat.mul (bias (2 ^ j) (2 ^ (j + 1)) A.n) B.p)
        (Nat.mul (bias (2 ^ j) (2 ^ (j + 1)) B.n) A.p)) with hDdef
  have hD : (D : ℤ) = valZ ((2 ^ (j + 1) : ℕ) : ℤ) C + bias (2 ^ j) (2 ^ (j + 1)) C.length := by
    have hn : Nat.sub (Nat.add A.n B.n) 1 = C.length := by rw [hlenC]; rfl
    rw [hDdef, hn]
    simp only [nat_sub_eq, nat_add_eq, nat_mul_eq]
    have hnn : (0 : ℤ) ≤ valZ ((2 ^ (j + 1) : ℕ) : ℤ) C + bias (2 ^ j) (2 ^ (j + 1)) C.length := by
      rw [← hEnc]; positivity
    have key : ((A.p * B.p + bias (2 ^ j) (2 ^ (j + 1)) A.n * bias (2 ^ j) (2 ^ (j + 1)) B.n +
        bias (2 ^ j) (2 ^ (j + 1)) C.length : ℕ) : ℤ) -
        ((bias (2 ^ j) (2 ^ (j + 1)) A.n * B.p + bias (2 ^ j) (2 ^ (j + 1)) B.n * A.p : ℕ) : ℤ) =
        valZ ((2 ^ (j + 1) : ℕ) : ℤ) C + bias (2 ^ j) (2 ^ (j + 1)) C.length := by
      simp only [Nat.cast_add, Nat.cast_mul]
      rw [hVA, hVB, hZ]; ring
    rw [Nat.cast_sub (by have := key ▸ hnn; omega)]
    exact key
  obtain ⟨hDlt, hDub, hDenc⟩ := dig_of_valZ (j := j) hCβ (by push_cast at hD ⊢; exact hD)
  have hDval : D = val (2 ^ (j + 1)) (enc (2 ^ j) C) := by
    rw [← hDenc, val_dig hX0 _ _ hDlt]
  have hencl : (enc (2 ^ j) C).length = C.length := by simp [enc]
  have hencX : ∀ e ∈ enc (2 ^ j) C, e < 2 ^ (j + 1) := fun e he => by
    have := enc_lt hβ0 (fun c hc => by have := (hCβ c hc).2; push_cast at this; exact this) e he
    omega
  -- masses of the offset digits of the product
  have hsumC : ((enc (2 ^ j) C).map fun e => ndist e (2 ^ j)).sum = (zabs1 C).toNat := by
    have : ub (2 ^ j) (enc (2 ^ j) C) = C := ub_enc (fun c hc => by
      have := (hCβ c hc).1; push_cast at this; exact this)
    have h2 := zabs1_ub (2 ^ j) (enc (2 ^ j) C)
    rw [this] at h2; rw [h2, Int.toNat_natCast]
  have hzC : zabs1 C ≤ ((la * lb : ℕ) : ℤ) := by
    have := zabs1_zmul (ub (2 ^ j) esA) (ub (2 ^ j) esB)
    rw [hzA, hzB] at this; push_cast; exact this
  have ht : (((enc (2 ^ j) C).drop (F.degree + 1)).map fun e => ndist e (2 ^ j)).sum <
      2 ^ (j + 1) - 1 := by
    have h1 : (((enc (2 ^ j) C).drop (F.degree + 1)).map fun e => ndist e (2 ^ j)).sum ≤
        ((enc (2 ^ j) C).map fun e => ndist e (2 ^ j)).sum := by
      rw [List.map_drop]
      have := List.sum_take_add_sum_drop
        (List.map (fun e => ndist e (2 ^ j)) (enc (2 ^ j) C)) (F.degree + 1)
      omega
    have h2 : (zabs1 C).toNat ≤ la * lb := by
      have := zabs1_nonneg C; omega
    omega
  have hfit := fitS_eq j F.bits (F.degree + 1) (by omega) (enc (2 ^ j) C) hencX hdeg ht
  have hnC : Nat.sub (Nat.add A.n B.n) 1 = (enc (2 ^ j) C).length := by
    rw [hencl, hlenC]; rfl
  simp only [pmul]
  rw [hX, hβ, hla, hlb, ← hDdef, hnC, hDval, nat_pow_eq, hfit, hencl]
  have hCβ' : ∀ c ∈ C, -(2 ^ j : ℤ) ≤ c ∧ c < 2 ^ j := fun c hc => by
    have := hCβ c hc; push_cast at this; exact this
  obtain ⟨hf1, hf2⟩ := fit_pack (j := j) (bits := F.bits) (by omega) (F.degree + 1) hCβ'
  have hz : ((2 ^ F.bits : ℕ) : ℤ) = Int.ofNat (Nat.pow 2 F.bits) := rfl
  refine ⟨hf1, ?_, ?_⟩
  · simp only [imul, ifit, IModel.mk.injEq, ← hC]
    refine ⟨by rw [hf2, hz], ?_⟩
    rw [zloss_enc (S := Nat.pow 2 F.bits) hS0 hSβ (F.degree + 1) C (fun c hc => (hCβ' c hc).1)]
    simp only [neg_eq, ediv_eq, Int.add_def, Int.mul_def, hzA, hzB, Int.ofNat_eq_natCast,
      nat_mul_eq, nat_add_eq, nat_sub_eq, nat_div_eq, nat_pow_eq]
    have := neg_ediv_neg (A.err * (lb + B.err) + B.err * la +
      ((((enc (2 ^ j) C).take (F.degree + 1)).map fun e => e % 2 ^ F.bits).sum +
       (((enc (2 ^ j) C).drop (F.degree + 1)).map fun e => ndist e (2 ^ j)).sum)) _ hS0
    push_cast at this ⊢
    rw [← this]
  · intro c hc
    simp only [imul, ifit, ← hC] at hc
    rw [← hz] at hc
    obtain ⟨c', hc', rfl⟩ := mem_zfloor hc
    have := abs_ediv_le hS0 (hCb c' hc')
    simp only [nat_mul_eq, nat_add_eq, nat_div_eq]
    push_cast at this ⊢
    exact this

theorem zfloor_all (T : ℤ) : ∀ (n : ℕ) (C : List ℤ), C.length ≤ n →
    zfloor T n C = C.map fun c => c / T
  | _, [], _ => by cases ‹ℕ› <;> simp [zfloor]
  | 0, _ :: _, h => by simp at h
  | n + 1, c :: C, h => by
    simp only [zfloor, List.map_cons, ediv_eq]
    rw [zfloor_all T n C (by simp at h; omega)]

theorem zloss_all (T : ℤ) : ∀ (n : ℕ) (C : List ℤ), C.length ≤ n →
    zloss T n C = (C.map fun c => c % T).sum
  | _, [], _ => by cases ‹ℕ› <;> simp [zloss]
  | 0, _ :: _, h => by simp at h
  | n + 1, c :: C, h => by
    simp only [zloss, List.map_cons, List.sum_cons, emod_eq, Int.add_def]
    rw [zloss_all T n C (by simp at h; omega)]

theorem bias_succ (β X n : ℕ) : bias β X (n + 1) = β + X * bias β X n := by
  have := bias_eq β X (List.replicate (n + 1) 0)
  have h2 := bias_eq β X (List.replicate n 0)
  simp only [List.length_replicate] at this h2
  rw [this, h2]
  simp [List.replicate_succ, List.map_cons, val]

theorem bias_min_max (β X a b : ℕ) :
    bias β X a + bias β X b = bias β X (nmin a b) + bias β X (nmax a b) := by
  rw [nmin_eq, nmax_eq]
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, Nat.add_comm]

theorem ediv_bounds {x : ℤ} {d β : ℕ} (hd : 0 < d) (h1 : -((d : ℤ) * β) ≤ x)
    (h2 : x < (d : ℤ) * β) : -(β : ℤ) ≤ x / d ∧ x / d < β := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have e1 := Int.ediv_mul_le x hd'.ne'
  have e2 := Int.lt_ediv_add_one_mul_self x hd'
  constructor
  · by_contra hc
    rw [not_le] at hc
    have : (x / d + 1) * d ≤ (-(β : ℤ)) * d := Int.mul_le_mul_of_nonneg_right (by omega) hd'.le
    nlinarith
  · by_contra hc
    rw [not_lt] at hc
    have : (β : ℤ) * d ≤ x / d * d := Int.mul_le_mul_of_nonneg_right hc hd'.le
    nlinarith

theorem dig_one (X p : ℕ) : dig X 1 p = [Nat.mod p X] := rfl

/-- Packed `constant 1`. -/
theorem pone_good (bits : ℕ) : Good bits (pone bits) (ione bits) := by
  intro _
  have hS : 2 ^ bits < 2 ^ (2 * bits + 95) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hX : base bits = 2 ^ (2 * bits + 95) * 2 := by rw [base_eq, pow_succ]
  have hlt : Nat.add (Nat.pow 2 bits) (half bits) < base bits := by
    rw [hX, half_eq, nat_add_eq, nat_pow_eq]; omega
  unfold PM.toI
  dsimp only [pone, ione]
  generalize base bits = X at hlt ⊢
  generalize half bits = β at hlt ⊢
  refine ⟨by rw [pow_one]; exact hlt, ?_, ?_⟩
  · rw [dig_one, nat_mod_eq, Nat.mod_eq_of_lt hlt]
    simp only [ub, List.map_cons, List.map_nil, nat_add_eq, Nat.cast_add, add_sub_cancel_right,
      Int.ofNat_eq_natCast, Nat.cast_zero]
  · intro c hc
    simp only [List.mem_singleton] at hc
    rw [hc, Int.ofNat_eq_natCast, abs_of_nonneg (by positivity)]

/-- Packed `constant 0`. -/
theorem pzero_good (bits : ℕ) : Good bits (pzero bits) izero := by
  intro _
  have hlt : half bits < base bits := by
    rw [base_eq, half_eq]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  unfold PM.toI
  dsimp only [pzero, izero]
  generalize base bits = X at hlt ⊢
  generalize half bits = β at hlt ⊢
  refine ⟨by rw [pow_one]; exact hlt, ?_, ?_⟩
  · rw [dig_one, nat_mod_eq, Nat.mod_eq_of_lt hlt]
    simp only [ub, List.map_cons, List.map_nil, sub_self, IModel.mk.injEq]
    exact ⟨trivial, rfl⟩
  · intro c hc
    simp only [List.mem_singleton] at hc
    rw [hc]; exact le_refl _

/-- **Exact packed sum.** -/
theorem padd_good (F : Format) {A B : PM} {a b : IModel} (hA : Good F.bits A a)
    (hB : Good F.bits B b) : Good F.bits (padd F A B) (iadd F a b) := by
  intro hok
  obtain ⟨j, hj⟩ : ∃ j, 2 * F.bits + 95 = j := ⟨_, rfl⟩
  have hX : base F.bits = 2 ^ (j + 1) := by rw [← hj]; rfl
  have hβ : half F.bits = 2 ^ j := by rw [← hj]; rfl
  have hX0 : 0 < 2 ^ (j + 1) := Nat.two_pow_pos _
  simp only [padd, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hok
  obtain ⟨⟨⟨hAok, hBok⟩, hn⟩, hbd⟩ := hok
  obtain ⟨hpA, rfl, hbA⟩ := hA hAok
  obtain ⟨hpB, rfl, hbB⟩ := hB hBok
  simp only [nat_add_eq, nmax_eq] at hn hbd
  rw [hβ] at hbd
  rw [hX] at hpA hpB
  simp only [PM.toI, hX, hβ] at hbA hbB ⊢
  set esA := dig (2 ^ (j + 1)) A.n A.p with hesA
  set esB := dig (2 ^ (j + 1)) B.n B.p with hesB
  have hvA : val (2 ^ (j + 1)) esA = A.p := val_dig hX0 _ _ hpA
  have hvB : val (2 ^ (j + 1)) esB = B.p := val_dig hX0 _ _ hpB
  have hlA : esA.length = A.n := length_dig _ _ _
  have hlB : esB.length = B.n := length_dig _ _ _
  set C := zadd (ub (2 ^ j) esA) (ub (2 ^ j) esB) with hC
  have hCb : ∀ c ∈ C, |c| ≤ ((A.bd + B.bd : ℕ) : ℤ) := fun c hc => by
    push_cast
    exact abs_zadd_le hbA hbB (by positivity) (by positivity) c hc
  have hCβ : ∀ c ∈ C, -(2 ^ j : ℤ) ≤ c ∧ c < 2 ^ j := fun c hc => by
    have h1 := hCb c hc
    have h2 : ((A.bd + B.bd : ℕ) : ℤ) < ((2 ^ j : ℕ) : ℤ) := by exact_mod_cast hbd
    push_cast at h1 h2
    rw [abs_le] at h1; constructor <;> linarith
  have hlenC : C.length = max A.n B.n := by
    rw [hC, length_zadd, length_ub, length_ub, hlA, hlB]
  have hVA : (A.p : ℤ) = valZ ((2 ^ (j + 1) : ℕ) : ℤ) (ub (2 ^ j) esA) +
      bias (2 ^ j) (2 ^ (j + 1)) A.n := by
    rw [valZ_ub, hvA, hlA]; ring
  have hVB : (B.p : ℤ) = valZ ((2 ^ (j + 1) : ℕ) : ℤ) (ub (2 ^ j) esB) +
      bias (2 ^ j) (2 ^ (j + 1)) B.n := by
    rw [valZ_ub, hvB, hlB]; ring
  have hbm := bias_min_max (2 ^ j) (2 ^ (j + 1)) A.n B.n
  rw [nmax_eq] at hbm
  have hkey : ((A.p + B.p : ℕ) : ℤ) - (bias (2 ^ j) (2 ^ (j + 1)) (nmin A.n B.n) : ℕ) =
      valZ ((2 ^ (j + 1) : ℕ) : ℤ) C + bias (2 ^ j) (2 ^ (j + 1)) C.length := by
    rw [hlenC, hC, valZ_zadd]
    have : ((bias (2 ^ j) (2 ^ (j + 1)) A.n : ℕ) : ℤ) + bias (2 ^ j) (2 ^ (j + 1)) B.n =
        (bias (2 ^ j) (2 ^ (j + 1)) (nmin A.n B.n) : ℕ) +
          bias (2 ^ j) (2 ^ (j + 1)) (max A.n B.n) := by
      exact_mod_cast hbm
    rw [Nat.cast_add, hVA, hVB]; linarith
  have hnn : (0 : ℤ) ≤ valZ ((2 ^ (j + 1) : ℕ) : ℤ) C + bias (2 ^ j) (2 ^ (j + 1)) C.length := by
    rw [← valZ_enc _ _ C (fun c hc => by have := (hCβ c hc).1; push_cast; exact this)]
    positivity
  have hD : ((Nat.sub (Nat.add A.p B.p) (bias (2 ^ j) (2 ^ (j + 1)) (nmin A.n B.n)) : ℕ) : ℤ) =
      valZ ((2 ^ (j + 1) : ℕ) : ℤ) C + bias (2 ^ j) (2 ^ (j + 1)) C.length := by
    rw [nat_sub_eq, nat_add_eq, Nat.cast_sub (by have := hkey ▸ hnn; omega)]
    exact hkey
  obtain ⟨h1, h2, -⟩ := dig_of_valZ hCβ (by exact_mod_cast hD)
  rw [hlenC] at h1 h2
  have hlen : C.length ≤ F.degree + 1 := by rw [hlenC]; exact hn
  refine ⟨?_, ?_, ?_⟩
  · simp only [padd, nmax_eq]; rw [hX, hβ]; exact h1
  · simp only [padd, nmax_eq, iadd, ifit, IModel.mk.injEq, ← hC]
    rw [hβ, hX, h2, zfloor_all _ _ _ hlen, zloss_all _ _ _ hlen]
    refine ⟨?_, ?_⟩
    · simp only [Int.ofNat_eq_natCast, Nat.cast_one, Int.ediv_one, List.map_id']
    · simp [neg_eq, ediv_eq]
  · intro c hc
    simp only [iadd, ifit, ← hC] at hc
    rw [zfloor_all _ _ _ hlen] at hc
    simp only [List.mem_map] at hc
    obtain ⟨c', hc', rfl⟩ := hc
    simp only [padd, nat_add_eq, Int.ofNat_eq_natCast, Nat.cast_one, Int.ediv_one]
    have := hCb c' hc'
    push_cast at this ⊢
    exact this

theorem isNeg_spec : ∀ z : ℤ, z = if isNeg z then -(z.natAbs : ℤ) else (z.natAbs : ℤ)
  | Int.ofNat n => by simp [isNeg]
  | Int.negSucc n => by
    simp only [isNeg, ↓reduceIte]
    rw [Int.natAbs_negSucc, Int.negSucc_eq]; push_cast; ring

theorem enc_ub (β : ℕ) (es : List ℕ) : enc β (ub β es) = es := by
  simp only [enc, ub, List.map_map]
  conv_rhs => rw [← List.map_id es]
  apply List.map_congr_left; intro e _
  simp

theorem zscale_eq_map (c : ℤ) (B : List ℤ) : zscale c B = B.map fun b => c * b := by
  induction B with
  | nil => rfl
  | cons b B ih => simp only [zscale, List.map_cons, Int.mul_def, ih]

theorem zmul_single (a : ℤ) : ∀ C : List ℤ, C ≠ [] → zmul [a] C = zscale a C
  | [], h => absurd rfl h
  | c :: C, _ => by
    simp only [zmul, zscale]
    cases h : zscale a C <;> simp [zadd]

theorem val_cons (X e : ℕ) (es : List ℕ) : val X (e :: es) = e + X * val X es := rfl

/-- The scaled digits of one offset digit, as an integer. -/
theorem scY_cast {β nu den : ℕ} {neg : Bool} {num c : ℤ}
    (hnum : num = if neg then -(nu : ℤ) else (nu : ℤ)) (hc : -(β : ℤ) ≤ c)
    (hy : |num * c| < (den : ℤ) * β) :
    (((bif neg then Nat.sub (Nat.add (Nat.mul nu β) (Nat.mul den β)) (Nat.mul nu (c + β).toNat)
      else Nat.sub (Nat.add (Nat.mul nu (c + β).toNat) (Nat.mul den β)) (Nat.mul nu β)) : ℕ) : ℤ) =
      num * c + den * β := by
  have he : (((c + β).toNat : ℕ) : ℤ) = c + β := Int.toNat_of_nonneg (by omega)
  rw [abs_lt] at hy
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte] at hnum
    subst hnum
    simp only [Bool.cond_false, nat_sub_eq, nat_add_eq, nat_mul_eq]
    have : nu * β ≤ nu * (c + β).toNat + den * β := by
      have h2 : ((nu * β : ℕ) : ℤ) ≤ ((nu * (c + β).toNat + den * β : ℕ) : ℤ) := by
        push_cast; rw [he]; nlinarith
      exact_mod_cast h2
    rw [Nat.cast_sub this]; push_cast; rw [he]; ring
  · simp only [↓reduceIte] at hnum
    subst hnum
    simp only [Bool.cond_true, nat_sub_eq, nat_add_eq, nat_mul_eq]
    have : nu * (c + β).toNat ≤ nu * β + den * β := by
      have h2 : ((nu * (c + β).toNat : ℕ) : ℤ) ≤ ((nu * β + den * β : ℕ) : ℤ) := by
        push_cast; rw [he]; nlinarith
      exact_mod_cast h2
    rw [Nat.cast_sub this]; push_cast; rw [he]; ring

theorem scR_eq {β nu den : ℕ} {neg : Bool} {num : ℤ} (hden : 0 < den)
    (hnum : num = if neg then -(nu : ℤ) else (nu : ℤ)) : ∀ C : List ℤ,
    (∀ c ∈ C, -(β : ℤ) ≤ c ∧ c < β ∧ |num * c| < (den : ℤ) * β) →
    (scR (2 * β) β nu den neg C.length (val (2 * β) (enc β C))).1 =
        val (2 * β) (enc β (C.map fun c => num * c / den)) ∧
      ((scR (2 * β) β nu den neg C.length (val (2 * β) (enc β C))).2 : ℤ) =
        (C.map fun c => num * c % den).sum
  | [], _ => by simp [scR, enc, val]
  | c :: C, h => by
    obtain ⟨ih1, ih2⟩ := scR_eq hden hnum C (fun x hx => h x (by simp [hx]))
    obtain ⟨hc1, hc2, hc3⟩ := h c (by simp)
    have he : (((c + β).toNat : ℕ) : ℤ) = c + β := Int.toNat_of_nonneg (by omega)
    have hlt : (c + β).toNat < 2 * β := by omega
    have hmod : Nat.mod (val (2 * β) (enc β (c :: C))) (2 * β) = (c + β).toNat := by
      simp only [enc, List.map_cons, val_cons, nat_mod_eq]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hdiv : Nat.div (val (2 * β) (enc β (c :: C))) (2 * β) = val (2 * β) (enc β C) := by
      simp only [enc, List.map_cons, val_cons, nat_div_eq]
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt, Nat.zero_add]
    have hy := scY_cast (neg := neg) hnum hc1 hc3
    have hd : (den : ℤ) ≠ 0 := by exact_mod_cast hden.ne'
    simp only [List.length_cons, scR, hmod, hdiv]
    generalize hY : (bif neg then Nat.sub (Nat.add (Nat.mul nu β) (Nat.mul den β))
      (Nat.mul nu (c + β).toNat) else Nat.sub (Nat.add (Nat.mul nu (c + β).toNat) (Nat.mul den β))
      (Nat.mul nu β)) = Y at hy
    have hq : ((Nat.div Y den : ℕ) : ℤ) = num * c / den + β := by
      rw [nat_div_eq, Int.natCast_div, hy, Int.add_mul_ediv_left _ _ hd]
    have hr : ((Nat.mod Y den : ℕ) : ℤ) = num * c % den := by
      rw [nat_mod_eq, Int.natCast_mod, hy, Int.add_mul_emod_self_left]
    constructor
    · simp only [enc, List.map_cons, val_cons, nat_add_eq, nat_mul_eq] at ih1 ⊢
      rw [ih1]
      congr 1
      omega
    · simp only [nat_add_eq, Nat.cast_add, hr, ih2, List.map_cons, List.sum_cons]

/-- **Exact packed scaling by a rational weight.** -/
theorem pscale_good (F : Format) (q : ℚ) {B : PM} {b : IModel} (hB : Good F.bits B b) :
    Good F.bits (pscale F q B) (iscale F q b) := by
  intro hok
  obtain ⟨j, hj⟩ : ∃ j, 2 * F.bits + 95 = j := ⟨_, rfl⟩
  have hX : base F.bits = 2 * 2 ^ j := by rw [← hj, base_eq, pow_succ, Nat.mul_comm]
  have hβ : half F.bits = 2 ^ j := by rw [← hj]; rfl
  have hX0 : 0 < 2 * 2 ^ j := by positivity
  have hden : 0 < q.den := q.den_pos
  simp only [pscale, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hok
  obtain ⟨⟨⟨hBok, hn0⟩, hn⟩, hbd⟩ := hok
  obtain ⟨hpB, rfl, hbB⟩ := hB hBok
  simp only [nat_mul_eq] at hbd
  rw [hβ] at hbd
  rw [hX] at hpB
  simp only [PM.toI, hX, hβ] at hbB ⊢
  set es := dig (2 * 2 ^ j) B.n B.p with hes
  have hv : val (2 * 2 ^ j) es = B.p := val_dig hX0 _ _ hpB
  have hl : es.length = B.n := length_dig _ _ _
  have hlt : ∀ e ∈ es, e < 2 * 2 ^ j := dig_lt hX0 _ _
  set C := ub (2 ^ j) es with hC
  have hCe : enc (2 ^ j) C = es := enc_ub _ _
  have hCl : C.length = B.n := by rw [hC, length_ub, hl]
  set num := q.num with hnum
  set nu := num.natAbs with hnu
  have hnum' := isNeg_spec num
  have habs : ∀ c ∈ C, |num * c| ≤ ((nu * B.bd : ℕ) : ℤ) := fun c hc => by
    rw [abs_mul, Nat.cast_mul, hnu, Int.natCast_natAbs]
    exact mul_le_mul_of_nonneg_left (hbB c hc) (abs_nonneg _)
  have hbd' : ((nu * B.bd : ℕ) : ℤ) < (q.den : ℤ) * (2 ^ j : ℕ) := by exact_mod_cast hbd
  have hCr : ∀ c ∈ C, -((2 ^ j : ℕ) : ℤ) ≤ c ∧ c < ((2 ^ j : ℕ) : ℤ) ∧
      |num * c| < (q.den : ℤ) * ((2 ^ j : ℕ) : ℤ) := fun c hc => by
    obtain ⟨e, he, rfl⟩ := mem_ub hc
    have := hlt e he
    refine ⟨by omega, by omega, (habs _ hc).trans_lt hbd'⟩
  have hsc := scR_eq (β := 2 ^ j) (nu := nu) (neg := isNeg num) hden hnum' C hCr
  rw [hCe, hv, hCl] at hsc
  set C' := C.map fun c => num * c / q.den with hC'
  have hC'r : ∀ c ∈ C', -(2 ^ j : ℤ) ≤ c ∧ c < 2 ^ j := fun c hc => by
    simp only [hC', List.mem_map] at hc
    obtain ⟨c, hc, rfl⟩ := hc
    have h3 := (hCr c hc).2.2
    rw [abs_lt] at h3
    have := ediv_bounds (x := num * c) (β := 2 ^ j) hden (by linarith) h3.2
    push_cast at this; exact this
  have hv' := valZ_enc (2 * 2 ^ j) (2 ^ j) C' (fun c hc => by
    have := (hC'r c hc).1; push_cast; exact this)
  have hlen' : C'.length = B.n := by rw [hC', List.length_map, hCl]
  rw [hlen'] at hv'
  have h2j : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ, Nat.mul_comm]
  rw [h2j] at hv'
  obtain ⟨h1, h2, -⟩ := dig_of_valZ (p := val (2 ^ (j + 1)) (enc (2 ^ j) C')) hC'r
    (by rw [hv', hlen'])
  rw [hlen', ← h2j] at h1 h2
  have hlenB : C.length ≤ F.degree + 1 := by rw [hCl]; exact hn
  have hne : C ≠ [] := by intro h; rw [h] at hCl; simp at hCl; omega
  have hzs : zfloor (Int.ofNat q.den) (F.degree + 1) (zmul [q.num] C) = C' := by
    rw [zmul_single _ _ hne, zfloor_all _ _ _ (by rw [length_zscale]; exact hlenB),
      zscale_eq_map, List.map_map]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [pscale]; rw [hX, hβ, hsc.1]; exact h1
  · simp only [pscale, iscale, ifit, IModel.mk.injEq]
    rw [hX, hβ, hsc.1, hzs, h2]
    refine ⟨rfl, ?_⟩
    rw [zmul_single _ _ hne, zloss_all _ _ _ (by rw [length_zscale]; exact hlenB),
      zscale_eq_map, List.map_map]
    have hsum : ((C.map ((fun c => c % Int.ofNat q.den) ∘ fun b => q.num * b)).sum) =
        (C.map fun c => num * c % q.den).sum := rfl
    rw [hsum, ← hsc.2]
    simp only [neg_eq, ediv_eq, Int.add_def, Int.mul_def, zabs_eq, Int.ofNat_eq_natCast,
      nat_mul_eq, nat_add_eq, nat_sub_eq, nat_div_eq]
    have := neg_ediv_neg (B.err * nu +
      (scR (2 * 2 ^ j) (2 ^ j) nu q.den (isNeg num) B.n B.p).2) _ hden
    rw [← this]
    push_cast
    rw [hnu, Int.natCast_natAbs]
  · intro c hc
    simp only [iscale, ifit] at hc
    rw [hzs] at hc
    simp only [hC', List.mem_map] at hc
    obtain ⟨c, hc, rfl⟩ := hc
    have := abs_ediv_le hden (habs c hc)
    have hab : (nu : ℤ) = |q.num| := by rw [hnu, Int.natCast_natAbs]
    simp only [pscale, nat_mul_eq, nat_add_eq, nat_div_eq]
    push_cast at this ⊢
    rw [hab] at this
    exact this

theorem packL_eq (X β : ℕ) : ∀ C : List ℤ, packL X β C = val X (enc β C)
  | [] => rfl
  | c :: C => by
    simp only [packL, enc, List.map_cons, val_cons, nat_add_eq, nat_mul_eq]
    rw [packL_eq X β C]; rfl

theorem natAbs_le_maxAbs : ∀ {C : List ℤ} {c : ℤ}, c ∈ C → c.natAbs ≤ maxAbs C
  | [], _, h => by simp at h
  | a :: C, c, h => by
    simp only [maxAbs, nmax_eq]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (natAbs_le_maxAbs h).trans (le_max_right _ _)

/-- Packing integer numerators is exact whenever its check passes. -/
theorem pack_good (bits : ℕ) (m : IModel) : Good bits (PM.pack bits m) m := by
  intro hok
  obtain ⟨j, hj⟩ : ∃ j, 2 * bits + 95 = j := ⟨_, rfl⟩
  have hX : base bits = 2 ^ (j + 1) := by rw [← hj]; rfl
  have hβ : half bits = 2 ^ j := by rw [← hj]; rfl
  simp only [PM.pack, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hok
  obtain ⟨hmax, hneg⟩ := hok
  rw [hβ] at hmax
  have hb : ∀ c ∈ m.coeffs, |c| ≤ ((maxAbs m.coeffs : ℕ) : ℤ) := fun c hc => by
    rw [← Int.natCast_natAbs]; exact_mod_cast natAbs_le_maxAbs hc
  have hr : ∀ c ∈ m.coeffs, -(2 ^ j : ℤ) ≤ c ∧ c < 2 ^ j := fun c hc => by
    have h1 := hb c hc
    have h2 : ((maxAbs m.coeffs : ℕ) : ℤ) < ((2 ^ j : ℕ) : ℤ) := by exact_mod_cast hmax
    push_cast at h2
    rw [abs_le] at h1; constructor <;> linarith
  have hv := valZ_enc (2 ^ (j + 1)) (2 ^ j) m.coeffs (fun c hc => by
    have := (hr c hc).1; push_cast; exact this)
  obtain ⟨h1, h2, -⟩ := dig_of_valZ hr (by exact_mod_cast hv)
  have he : 0 ≤ m.err := by
    cases h : m.err with
    | ofNat n => exact Int.natCast_nonneg n
    | negSucc n => rw [h] at hneg; simp [isNeg] at hneg
  refine ⟨?_, ?_, hb⟩
  · simp only [PM.pack]; rw [hX, hβ, packL_eq]; exact h1
  · simp only [PM.toI, PM.pack]
    rw [hX, hβ, packL_eq, h2, Int.ofNat_eq_natCast, Int.toNat_of_nonneg he]

theorem ppow_good (F : Format) {x : PM} {xi : IModel} (hx : Good F.bits x xi) :
    ∀ n, Good F.bits (ppow F x n) (ipow F xi n)
  | 0 => pone_good F.bits
  | n + 1 => pmul_good F (ppow_good F hx n) hx

/-- Packed inputs with their integer numerators. -/
def PIn.Good (bits : ℕ) (pa : PIn) (ia : IInputs) : Prop :=
  Fast.Good bits pa.u ia.u ∧ Fast.Good bits pa.z ia.z ∧ Fast.Good bits pa.cos ia.cos ∧
    Fast.Good bits pa.sin ia.sin

theorem pack_inputs_good (bits : ℕ) (ia : IInputs) : PIn.Good bits (PIn.pack bits ia) ia :=
  ⟨pack_good bits _, pack_good bits _, pack_good bits _, pack_good bits _⟩

theorem pmono_good (F : Format) {pa : PIn} {ia : IInputs} (h : PIn.Good F.bits pa ia)
    (a b c d : ℕ) : Good F.bits (pmono F pa a b c d) (imono F ia a b c d) :=
  pmul_good F (pmul_good F (pmul_good F (ppow_good F h.1 a) (ppow_good F h.2.1 b))
    (ppow_good F h.2.2.1 c)) (ppow_good F h.2.2.2 d)

theorem getO_map {α β : Type} (f : α → β) : ∀ (L : List α) (i : ℕ),
    getO (L.map f) i = (getO L i).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: L, i + 1 => getO_map f L i

theorem powsFrom_good (F : Format) {x : PM} {xi : IModel} (hx : Good F.bits x xi) :
    ∀ (n : ℕ) (cur : PM) (i0 : ℕ), Good F.bits cur (ipow F xi i0) →
      ∀ (i : ℕ) (v : PM), getO (powsFrom F x cur n) i = some v → Good F.bits v (ipow F xi (i0 + i))
  | 0, _, _, _, _, _, h => by simp [powsFrom, getO] at h
  | n + 1, cur, i0, hc, 0, v, h => by
    simp only [powsFrom, getO, Option.some.injEq] at h
    rw [← h]; exact hc
  | n + 1, cur, i0, hc, i + 1, v, h => by
    simp only [powsFrom, getO] at h
    have := powsFrom_good F hx n (pmul F cur x) (i0 + 1) (pmul_good F hc hx) i v h
    rwa [Nat.add_assoc, Nat.add_comm 1 i] at this

theorem look_good (F : Format) {pa : PIn} {ia : IInputs} (h : PIn.Good F.bits pa ia)
    (n a b c d : ℕ) (v : PM) (hv : look (table F pa n) a b c d = some v) :
    Good F.bits v (imono F ia a b c d) := by
  have hp : ∀ {x : PM} {xi : IModel}, Good F.bits x xi → ∀ (i : ℕ) (w : PM),
      getO (powsFrom F x (pone F.bits) n) i = some w → Good F.bits w (ipow F xi i) :=
    fun hx i w hw => by
      have := powsFrom_good F hx n (pone F.bits) 0 (pone_good F.bits) i w hw
      rwa [Nat.zero_add] at this
  simp only [look, table, getO_map] at hv
  cases hu : getO (powsFrom F pa.u (pone F.bits) n) a with
  | none => simp [hu] at hv
  | some pu =>
    cases hz : getO (powsFrom F pa.z (pone F.bits) n) b with
    | none => simp [hu, hz, getO_map] at hv
    | some pb =>
      cases hc : getO (powsFrom F pa.cos (pone F.bits) n) c with
      | none => simp [hu, hz, hc, getO_map] at hv
      | some pcc =>
        cases hs : getO (powsFrom F pa.sin (pone F.bits) n) d with
        | none => simp [hu, hz, hc, hs, getO_map] at hv
        | some pss =>
          simp only [hu, hz, hc, hs, getO_map, Option.map_some, Option.bind_some,
            Option.some.injEq] at hv
          rw [← hv]
          exact pmul_good F (pmul_good F (pmul_good F (hp h.1 a pu hu) (hp h.2.1 b pb hz))
            (hp h.2.2.1 c pcc hc)) (hp h.2.2.2 d pss hs)

theorem pmonoT_good (F : Format) {pa : PIn} {ia : IInputs} (h : PIn.Good F.bits pa ia)
    (n : ℕ) (m : Tm) : Good F.bits (pmonoT F pa (table F pa n) m) (imono F ia m.a m.b m.c m.d) := by
  unfold pmonoT
  split
  · rename_i v hv; exact look_good F h n _ _ _ _ v hv
  · exact pmono_good F h _ _ _ _

theorem ppolyT_good (F : Format) {pa : PIn} {ia : IInputs} (h : PIn.Good F.bits pa ia) (n : ℕ) :
    ∀ p : SP, Good F.bits (ppolyT F pa (table F pa n) p) (ipoly F ia p)
  | [] => pzero_good F.bits
  | m :: ms => padd_good F (pscale_good F m.q (pmonoT_good F h n m)) (ppolyT_good F h n ms)

theorem matches_of_eq {m v : Model} (h : m = v) : Matches m v := h ▸ ⟨rfl, rfl⟩

theorem toI_of_good {bits : ℕ} {m : PM} {a : IModel} (h : Good bits m a) (hok : m.ok = true) :
    Good bits m (m.toI bits) := by
  rw [(h hok).2.1]; exact h

theorem qdig_spec {β D : ℕ} {c : ℚ} (hβ : 0 < β) (h : (qdig β D c).2 = true) :
    (qdig β D c).1 < 2 * β ∧ ((qdig β D c).1 : ℤ) - β = c.num * ((D / c.den : ℕ) : ℤ) := by
  unfold qdig at h ⊢
  simp only [nat_div_eq] at h ⊢
  generalize D / c.den = s at h ⊢
  rcases hc : c.num with n | n
  · simp only [hc, Nat.blt_eq, nat_mul_eq, nat_add_eq] at h ⊢
    refine ⟨by omega, ?_⟩
    rw [Int.ofNat_eq_natCast]; push_cast; ring
  · simp only [hc, Nat.ble_eq, nat_mul_eq, nat_sub_eq] at h ⊢
    refine ⟨by omega, ?_⟩
    rw [Nat.cast_sub h, Int.negSucc_eq]; push_cast; ring

theorem packQ_spec {X β D : ℕ} : ∀ {cs : List ℚ}, (packQ X β D cs).2 = true →
    (packQ X β D cs).1 = val X (cs.map fun c => (qdig β D c).1) ∧
      ∀ c ∈ cs, (qdig β D c).2 = true ∧ D % c.den = 0
  | [], _ => ⟨rfl, by simp⟩
  | c :: cs, h => by
    simp only [packQ, Bool.and_eq_true, nat_mod_eq] at h
    obtain ⟨⟨hd, hm⟩, ht⟩ := h
    replace hm := Nat.eq_of_beq_eq_true hm
    obtain ⟨ih1, ih2⟩ := packQ_spec ht
    refine ⟨?_, ?_⟩
    · simp only [packQ, List.map_cons, val_cons, nat_add_eq, nat_mul_eq, ih1]
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨hd, hm⟩
      · exact ih2 x hx

theorem grid_cast {D : ℕ} {c : ℚ} (hD : 0 < D) (h : D % c.den = 0) :
    1 / (D : ℚ) * ((c.num * ((D / c.den : ℕ) : ℤ) : ℤ) : ℚ) = c := by
  have hd : c.den ∣ D := Nat.dvd_of_mod_eq_zero h
  have h0 : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_pos.ne'
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hd h0]
  conv_rhs => rw [← Rat.num_div_den c]
  field_simp

theorem qerr_spec {D : ℕ} {r : ℚ} {e : ℕ} (hD : 0 < D) (h : qerr D r = some e) :
    (e : ℚ) / D = r := by
  unfold qerr at h
  rcases hc : r.num with n | n
  · simp only [hc, Bool.cond_eq_ite] at h
    split at h
    · rename_i hm
      simp only [Option.some.injEq] at h
      subst h
      have := grid_cast (c := r) hD (by simpa [nat_mod_eq] using Nat.eq_of_beq_eq_true hm)
      rw [hc] at this
      conv_rhs => rw [← this]
      simp only [nat_mul_eq, nat_div_eq]
      rw [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul]
      ring
    · simp at h
  · simp [hc] at h

/-- **Packed comparison.** If `outBEq` accepts, `out` is exactly the model read back from `v`. -/
theorem outBEq_eq {bits : ℕ} {v : PM} {out : Model} (h : outBEq bits v out = true) :
    (v.toI bits).toModel bits = out := by
  obtain ⟨j, hj⟩ : ∃ j, 2 * bits + 95 = j := ⟨_, rfl⟩
  have hX : base bits = 2 * 2 ^ j := by rw [← hj, base_eq, pow_succ, Nat.mul_comm]
  have hβ : half bits = 2 ^ j := by rw [← hj]; rfl
  have hD : (0 : ℕ) < 2 ^ bits := Nat.two_pow_pos _
  unfold outBEq at h
  rw [hX, hβ, nat_pow_eq] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hr, hn⟩, hpv⟩, he⟩ := h
  replace hn := Nat.eq_of_beq_eq_true hn
  replace hpv := Nat.eq_of_beq_eq_true hpv
  obtain ⟨hv, hall⟩ := packQ_spec hr
  set ds := out.poly.map fun c => (qdig (2 ^ j) (2 ^ bits) c).1 with hds
  have hlt : ∀ e ∈ ds, e < 2 * 2 ^ j := fun e he' => by
    simp only [hds, List.mem_map] at he'
    obtain ⟨c, hc, rfl⟩ := he'
    exact (qdig_spec (Nat.two_pow_pos j) (hall c hc).1).1
  have hdig : dig (base bits) v.n v.p = ds := by
    rw [hX, ← hpv, hv, ← hn, show out.poly.length = ds.length by simp [hds]]
    exact dig_val ds hlt
  rw [toModel_eq]
  unfold PM.toI
  rw [hdig, hβ]
  cases out with
  | mk poly radius =>
  rw [Model.mk.injEq]
  refine ⟨?_, ?_⟩
  · simp only [qOf, ub, hds, List.map_map]
    conv_rhs => rw [← List.map_id poly]
    apply List.map_congr_left
    intro c hc
    simp only [Function.comp_apply, id]
    rw [(qdig_spec (Nat.two_pow_pos j) (hall c hc).1).2]
    exact_mod_cast grid_cast hD (hall c hc).2
  · generalize hq : qerr (2 ^ bits) radius = q at he
    cases q with
    | none => simp at he
    | some e =>
      replace he := Nat.eq_of_beq_eq_true he
      rw [Int.ofNat_eq_natCast, ← he, ← qerr_spec hD hq]
      push_cast; ring

/-- Soundness of `run`: every accepted list of suffix models yields a block certificate. -/
theorem run_sound (F : Format) {pa : PIn} {ia : IInputs} (h : PIn.Good F.bits pa ia) (n k : ℕ) :
    ∀ (outs : List Model) (p : SP) (v : PM), run F pa (table F pa n) k p outs = some v →
      v.ok = true ∧ Good F.bits v (v.toI F.bits) ∧
        Blocks F (ia.toInputs F.bits) p ((v.toI F.bits).toModel F.bits) ∧
        ∀ out rest, outs = out :: rest → (v.toI F.bits).toModel F.bits = out
  | [], p, v, hv => by
    cases p with
    | cons _ _ => simp [run] at hv
    | nil =>
      simp only [run, Option.some.injEq] at hv
      subst hv
      have hg := pzero_good F.bits
      have hok : (pzero F.bits).ok = true := rfl
      refine ⟨hok, toI_of_good hg hok, ?_, fun _ _ h => by simp at h⟩
      rw [(hg hok).2.1, izero_eq]
      exact Blocks.nil
  | out :: rest, p, v, hv => by
    simp only [run] at hv
    split at hv
    · simp at hv
    · rename_i tail htail
      obtain ⟨tok, tgood, tblocks, -⟩ := run_sound F h n k rest (p.drop k) tail htail
      have hg := padd_good F (ppolyT_good F h n (p.take k)) tgood
      generalize hw : padd F (ppolyT F pa (table F pa n) (p.take k)) tail = w at hv hg
      simp only [Bool.cond_eq_ite, Bool.and_eq_true] at hv
      split at hv
      · rename_i hc
        simp only [Option.some.injEq] at hv
        subst hv
        have hI := (hg hc.1).2.1
        have hout := outBEq_eq hc.2
        refine ⟨hc.1, toI_of_good hg hc.1, ?_, fun o r hor => ?_⟩
        · rw [hout]
          refine Blocks.chunk k _ _ out (matches_of_eq (ipoly_eq F ia (p.take k))) tblocks ?_
          rw [← hout, hI, iadd_eq]
          exact ⟨rfl, rfl⟩
        · simp only [List.cons.injEq] at hor
          rw [hout, hor.1]
      · simp at hv

theorem inputs_eq {bits : ℕ} {ia : IInputs} {a : Inputs} (h : inputsBEq bits ia a = true) :
    a = ia.toInputs bits := by
  simp only [inputsBEq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hu, hz⟩, hc⟩, hs⟩ := h
  cases a
  simp only [IInputs.toInputs, modelBEq_eq hu, modelBEq_eq hz, modelBEq_eq hc, modelBEq_eq hs]

/-- **Certificate from one kernel evaluation.** If `check` accepts the published models
`out :: rest`, then `out` is the checked block enclosure of the whole sparse polynomial, with
exactly the chunks of size `k` of the rational certificate. -/
theorem blocks_of_check {F : Format} {a : Inputs} {p : SP} {out : Model} (k : ℕ)
    (rest : List Model) (h : check F a k p (out :: rest) = true) : Blocks F a p out := by
  simp only [check, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨hin, v, hv⟩ := h
  obtain ⟨-, -, hb, hout⟩ := run_sound F (pack_inputs_good F.bits _) tableSize k _ p v hv
  rw [inputs_eq hin, ← hout out rest rfl]
  exact hb

theorem runAll_mem {F : Format} {pa : PIn} {T : Table} {k : ℕ} :
    ∀ {ps : List (SP × List Model)} {e : SP × List Model}, runAll F pa T k ps = true → e ∈ ps →
      (run F pa T k e.1 e.2).isSome = true
  | _ :: _, _, h, .head _ => by
    simp only [runAll, Bool.and_eq_true] at h; exact h.1
  | _ :: _, _, h, .tail _ hm => by
    simp only [runAll, Bool.and_eq_true] at h; exact runAll_mem h.2 hm

/-- **Certificates from one shared kernel evaluation.** If `checkMany` accepts a list of
polynomials with their published suffix models, every member `(p, out :: rest)` of the list
yields its block certificate. The membership proof is a structural term
(`.head _`, `.tail _ (.head _)`, …), so nothing is evaluated again. -/
theorem blocks_of_checkMany {F : Format} {a : Inputs} {k : ℕ} {ps : List (SP × List Model)}
    (h : checkMany F a k ps = true) {p : SP} {out : Model} {rest : List Model}
    (hm : (p, out :: rest) ∈ ps) : Blocks F a p out := by
  simp only [checkMany, Bool.and_eq_true] at h
  obtain ⟨hin, hall⟩ := h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (runAll_mem hall hm)
  obtain ⟨-, -, hb, hout⟩ := run_sound F (pack_inputs_good F.bits _) tableSize k _ p v hv
  rw [inputs_eq hin, ← hout out rest rfl]
  exact hb

/-! ## Horner steps

A Horner run `v ↦ F.mul v x + q` (the `Steps` certificates of the harmonic Horner rows) on
packed numerators: `pstep` is the rounded product `pmul` followed by the exact sum. The published
coefficients are read into packed form by `PM.ofModel` with `Nat` arithmetic on their normal
forms, so the kernel performs no rational arithmetic on either side. -/

/-- Largest numerator magnitude of rational coefficients on the grid `1 / D`. -/
def qmax (D : ℕ) : List ℚ → ℕ
  | [] => 0
  | c :: cs => nmax (Nat.mul c.num.natAbs (Nat.div D c.den)) (qmax D cs)

/-- Packed form of a published dyadic model, read off its rational normal form with `Nat`
arithmetic only (valid when the model lies on the grid `2^-bits` and in the digit range). -/
def PM.ofModel (bits : ℕ) (m : Model) : PM :=
  let r := packQ (base bits) (half bits) (Nat.pow 2 bits) m.poly
  match qerr (Nat.pow 2 bits) m.radius with
  | some e => ⟨m.poly.length, r.1, e, qmax (Nat.pow 2 bits) m.poly, r.2⟩
  | none => ⟨0, 0, 0, 0, false⟩

/-- Exact (unrounded) sum of integer models, the mirror of `addModel`. -/
def iaddExact (A B : IModel) : IModel := ⟨zadd A.coeffs B.coeffs, Int.add A.err B.err⟩

theorem iaddExact_eq (bits : ℕ) (A B : IModel) :
    addModel (A.toModel bits) (B.toModel bits) = (iaddExact A B).toModel bits := by
  rw [toModel_eq, toModel_eq, toModel_eq]
  simp only [addModel, add_qOf, iaddExact, Model.mk.injEq, true_and, Int.add_def]
  push_cast; ring

theorem natAbs_le_qmax {D : ℕ} : ∀ {cs : List ℚ} {c : ℚ}, c ∈ cs →
    c.num.natAbs * (D / c.den) ≤ qmax D cs
  | [], _, h => by simp at h
  | a :: cs, c, h => by
    simp only [qmax, nmax_eq, nat_mul_eq, nat_div_eq]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (natAbs_le_qmax h).trans (le_max_right _ _)

/-- A packed published model reads back to that model. -/
theorem ofModel_spec {bits : ℕ} {m : Model} (hok : (PM.ofModel bits m).ok = true) :
    Good bits (PM.ofModel bits m) ((PM.ofModel bits m).toI bits) ∧
      ((PM.ofModel bits m).toI bits).toModel bits = m := by
  obtain ⟨j, hj⟩ : ∃ j, 2 * bits + 95 = j := ⟨_, rfl⟩
  have hX : base bits = 2 * 2 ^ j := by rw [← hj, base_eq, pow_succ, Nat.mul_comm]
  have hβ : half bits = 2 ^ j := by rw [← hj]; rfl
  have hβ0 : 0 < 2 ^ j := Nat.two_pow_pos j
  unfold PM.ofModel at hok ⊢
  generalize hq : qerr (Nat.pow 2 bits) m.radius = q at hok ⊢
  cases q with
  | none => simp at hok
  | some e =>
    simp only at hok ⊢
    have hout : outBEq bits ⟨m.poly.length, (packQ (base bits) (half bits) (Nat.pow 2 bits)
        m.poly).1, e, qmax (Nat.pow 2 bits) m.poly,
        (packQ (base bits) (half bits) (Nat.pow 2 bits) m.poly).2⟩ m = true := by
      simp only [outBEq, hq, hok, Nat.beq_refl, Bool.and_self]
    refine ⟨fun _ => ⟨?_, rfl, ?_⟩, outBEq_eq hout⟩
    · simp only
      rw [hX, hβ] at hok ⊢
      generalize Nat.pow 2 bits = D at hok ⊢
      obtain ⟨hv, hall⟩ := packQ_spec hok
      rw [hv]
      have := val_lt (X := 2 * 2 ^ j) (m.poly.map fun c => (qdig (2 ^ j) D c).1)
        (fun e he => by
          simp only [List.mem_map] at he
          obtain ⟨c, hc, rfl⟩ := he
          exact (qdig_spec hβ0 (hall c hc).1).1)
      rwa [List.length_map] at this
    · intro c hc
      unfold PM.toI at hc
      simp only at hc ⊢
      rw [hX, hβ] at hok hc
      generalize Nat.pow 2 bits = D at hok hc ⊢
      obtain ⟨hv, hall⟩ := packQ_spec hok
      have hd : dig (2 * 2 ^ j) m.poly.length (packQ (2 * 2 ^ j) (2 ^ j) D m.poly).1 =
          m.poly.map fun c => (qdig (2 ^ j) D c).1 := by
        rw [hv]
        have := dig_val (X := 2 * 2 ^ j) (m.poly.map fun c => (qdig (2 ^ j) D c).1)
          (fun e he => by
            simp only [List.mem_map] at he
            obtain ⟨c, hc, rfl⟩ := he
            exact (qdig_spec hβ0 (hall c hc).1).1)
        rwa [List.length_map] at this
      rw [hd] at hc
      simp only [ub, List.map_map, List.mem_map, Function.comp_apply] at hc
      obtain ⟨c', hc', rfl⟩ := hc
      rw [(qdig_spec hβ0 (hall c' hc').1).2, abs_mul, Int.abs_natCast, ← Int.natCast_natAbs]
      exact_mod_cast natAbs_le_qmax hc'

theorem iadd_short (F : Format) (A B : IModel)
    (h : (zadd A.coeffs B.coeffs).length ≤ F.degree + 1) : iadd F A B = iaddExact A B := by
  simp only [iadd, ifit, iaddExact, zfloor_all _ _ _ h, zloss_all _ _ _ h]
  simp [neg_eq, ediv_eq]

/-- Packed sum of models that fit the degree is the exact (unrounded) sum. -/
theorem padd_good_exact (F : Format) {A B : PM} {a b : IModel} (hA : Good F.bits A a)
    (hB : Good F.bits B b) : Good F.bits (padd F A B) (iaddExact a b) := by
  intro hok
  have hg := padd_good F hA hB hok
  simp only [padd, Bool.and_eq_true, Nat.ble_eq] at hok
  obtain ⟨⟨⟨hAok, hBok⟩, hn⟩, -⟩ := hok
  have ha := (hA hAok).2.1
  have hb := (hB hBok).2.1
  have hla : a.coeffs.length = A.n := by rw [← ha]; simp [PM.toI, length_ub, length_dig]
  have hlb : b.coeffs.length = B.n := by rw [← hb]; simp [PM.toI, length_ub, length_dig]
  rw [← iadd_short F a b (by rw [length_zadd, hla, hlb, ← nmax_eq]; exact hn)]
  exact hg

/-- Packed Horner step `a·x + q`: rounded product `F.mul a x`, then the exact sum `addModel`. -/
def pstep (F : Format) (X A Q : PM) : PM := padd F (pmul F A X) Q

theorem pstep_ok {F : Format} {X A Q : PM} (h : (pstep F X A Q).ok = true) :
    A.ok = true ∧ X.ok = true ∧ Q.ok = true := by
  simp only [pstep, padd, pmul, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA, hX⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hQ⟩, -⟩, -⟩ := h
  exact ⟨hA, hX, hQ⟩

theorem pstep_good (F : Format) {X A Q : PM} {x a q : IModel} (hX : Good F.bits X x)
    (hA : Good F.bits A a) (hQ : Good F.bits Q q) :
    Good F.bits (pstep F X A Q) (iaddExact (imul F a x) q) :=
  padd_good_exact F (pmul_good F hA hX) hQ

theorem pstep_model (F : Format) (x a q : IModel) :
    addModel (F.mul (a.toModel F.bits) (x.toModel F.bits)) (q.toModel F.bits) =
      (iaddExact (imul F a x) q).toModel F.bits := by
  rw [imul_eq, iaddExact_eq]

/-- Packed Horner run: fold `pstep` over the published coefficients `qs`. -/
def hsteps (F : Format) (X : PM) : PM → List Model → PM
  | A, [] => A
  | A, q :: qs => hsteps F X (pstep F X A (PM.ofModel F.bits q)) qs

theorem hsteps_ok {F : Format} {X : PM} : ∀ {qs : List Model} {A : PM},
    (hsteps F X A qs).ok = true → A.ok = true
  | [], _, h => h
  | _ :: _, _, h => (pstep_ok (hsteps_ok h)).1

/-- One packed Horner step against a published result `v`. -/
def checkStep (F : Format) (x a q v : Model) : Bool :=
  let V := pstep F (PM.ofModel F.bits x) (PM.ofModel F.bits a) (PM.ofModel F.bits q)
  V.ok && outBEq F.bits V v

/-- A published model with an accepted packed form is the model of its numerators. -/
theorem ofModel_good {bits : ℕ} {m : Model} (hok : (PM.ofModel bits m).ok = true) :
    ∃ i : IModel, Good bits (PM.ofModel bits m) i ∧ i.toModel bits = m :=
  ⟨_, ofModel_spec hok⟩

/-- **One Horner step from one Boolean fact** (the form of `channel_cons` checks). -/
theorem matches_of_checkStep {F : Format} {x a q v : Model} (h : checkStep F x a q v = true) :
    Matches (addModel (F.mul a x) q) v := by
  simp only [checkStep, Bool.and_eq_true] at h
  obtain ⟨hA, hX, hQ⟩ := pstep_ok h.1
  obtain ⟨x', gX, rfl⟩ := ofModel_good hX
  obtain ⟨a', gA, rfl⟩ := ofModel_good hA
  obtain ⟨q', gQ, rfl⟩ := ofModel_good hQ
  have hV := (pstep_good F gX gA gQ h.1).2.1
  refine matches_of_eq ?_
  rw [pstep_model, ← hV]
  exact outBEq_eq h.2

/-! ## Sanity -/

/-- **Sanity (accepted)**: the first radial-field monomial on the clock slab, the enclosure of
`first_radial_term`, from one kernel evaluation. -/
theorem check_fixture :
    Blocks ⟨7, 24⟩ clockFixture (DommaschkKam.dnR.take 1) ⟨[0, -7848 / 16777216], 2 / 16777216⟩ :=
  blocks_of_check 1 [] (by kernel_fact)

/-- **Sanity (rejected)**: one unit off in the last place of a coefficient is refused. -/
theorem check_rejects_fixture :
    check ⟨7, 24⟩ clockFixture 1 (DommaschkKam.dnR.take 1)
      [⟨[0, -7847 / 16777216], 2 / 16777216⟩] = false := by
  kernel_fact

private theorem checkMany_fixture_fact :
    checkMany ⟨7, 24⟩ clockFixture 1 [([], []),
      (DommaschkKam.dnR.take 1, [⟨[0, -7848 / 16777216], 2 / 16777216⟩])] = true := by
  kernel_fact

/-- **Sanity (shared)**: the same enclosure projected out of a two-entry `checkMany` fact. -/
theorem checkMany_fixture :
    Blocks ⟨7, 24⟩ clockFixture (DommaschkKam.dnR.take 1) ⟨[0, -7848 / 16777216], 2 / 16777216⟩ :=
  blocks_of_checkMany checkMany_fixture_fact (List.Mem.tail _ (List.Mem.head _))

end PlasmaLean.Design.DommaschkBounceTaylor.Fast
