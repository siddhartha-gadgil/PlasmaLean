/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.PoleJet
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Closed forms of the pole coefficients, and the instances of parametricity

The closed forms (found by computer algebra, `scripts/period_rigidity/pole_jet.py`):
`c₀ = K₀ L k (L+1)^8 (L+2)^2 ∏_{i=1}^{6} (k+i) (2L+2j+2−Lk) B` with
`B = (k−1)(L²k − 4Lj + 4L) + 4j(j−1)`; and on the family `Lk = 2L + 2j + 2`, where the factor
`2L + 2j + 2 − Lk` of `c₀` vanishes,
`32 c₁ = R₀ = K₁ L² k² (L+1)^8 (L+2)^3 ∏_{i=2}^{6} (k+i) · Q(L, k)` with `Q` of positive
coefficients. The family is parametrized integrally by `L = 2M`,
`j = Mk − 2M − 1` and by `k = 2K`, `j = LK − L − 1`. Everything is written over `Ops`, so
parametricity covers the closed forms too.

Part of Q-40 (N-219).
-/

@[expose] public section

namespace PlasmaLean.Fields.PoleJet

variable {α : Type*} (o : Ops α)

namespace Ops

/-- `a^n`. -/
def pow (a : α) (n : ℕ) : α := o.prod (List.replicate n a)

/-- `Σ c L^a k^b` over a list of terms `(c, a, b)`. -/
def evalTerms (ts : List (ℤ × ℕ × ℕ)) (L k : α) : α :=
  o.sum (ts.map fun t => o.mul (o.int t.1) (o.mul (o.pow L t.2.1) (o.pow k t.2.2)))

end Ops

/-- `K₀`. -/
def K0 : ℤ := -(2 ^ 213 * 3 ^ 50 * 5 ^ 25)
/-- `K₁`. -/
def K1 : ℤ := 2 ^ 215 * 3 ^ 50 * 5 ^ 25

variable (P : Par α)

/-- `B = (k−1)(L²k − 4Lj + 4L) + 4j(j−1)`. -/
def formB : α :=
  o.add (o.mul (o.sub P.k (o.int 1))
      (o.add (o.sub (o.mul (o.mul P.L P.L) P.k) (o.mul (o.int 4) (o.mul P.L P.j)))
        (o.mul (o.int 4) P.L)))
    (o.mul (o.int 4) (o.mul P.j (o.sub P.j (o.int 1))))

/-- `t = Lk − 2L − 2j − 2`. -/
def formT : α :=
  o.sub (o.sub (o.sub (o.mul P.L P.k) (o.mul (o.int 2) P.L)) (o.mul (o.int 2) P.j)) (o.int 2)

/-- The closed form of `c₀`. -/
def form0 : α :=
  o.mul (o.int K0) (o.prod [P.L, P.k, o.pow (o.add P.L (o.int 1)) 8, o.pow (o.add P.L (o.int 2)) 2,
    o.prod ((List.range 6).map fun i => o.add P.k (o.int (i + 1 : ℕ))), o.neg (formT o P),
    formB o P])

/-- The positive factor `Q(L, k)` of `R₀`. -/
def formQ : α :=
  o.evalTerms [(2, 4, 1), (2, 4, 0), (9, 3, 1), (18, 3, 0), (1, 2, 2), (19, 2, 1), (36, 2, 0),
    (2, 1, 2), (22, 1, 1), (28, 1, 0), (8, 0, 1), (8, 0, 0)] P.L P.k

/-- `R₀`. -/
def formR0 : α :=
  o.mul (o.int K1) (o.prod [P.L, P.L, P.k, P.k, o.pow (o.add P.L (o.int 1)) 8,
    o.pow (o.add P.L (o.int 2)) 3,
    o.prod ((List.range 5).map fun i => o.add P.k (o.int (i + 2 : ℕ))),
    formQ o P])

/-- The family `L = 2M`, `j = Mk − 2M − 1` (the parameter `M` in the slot of `L`). -/
def famE : Par α :=
  ⟨P.T, o.mul (o.int 2) P.L, o.sub (o.sub (o.mul P.L P.k) (o.mul (o.int 2) P.L)) (o.int 1), P.k⟩

/-- The family `k = 2K`, `j = LK − L − 1` (the parameter `K` in the slot of `k`). -/
def famO : Par α :=
  ⟨P.T, P.L, o.sub (o.sub (o.mul P.L P.k) P.L) (o.int 1), o.mul (o.int 2) P.k⟩

/-- The three differences that vanish identically: `c₀` minus its closed form, and `32 c₁ − R₀`
on the two parametrizations of `Lk = 2L + 2j + 2`. -/
def check : α × α × α :=
  (o.sub (pole o P).1 (form0 o P),
    o.sub (o.mul (o.int 32) (pole o (famE o P)).2) (formR0 o (famE o P)),
    o.sub (o.mul (o.int 32) (pole o (famO o P)).2) (formR0 o (famO o P)))

/-! ## Parametricity of the closed forms -/

section Rel

variable {β : Type*} {o} {o' : Ops β} {r : α → β → Prop} (h : Resp o o' r) {P} {Q : Par β}
  (hP : RP r P Q)
include h

theorem Resp.pow {a : α} {x : β} (ha : r a x) (n : ℕ) : r (o.pow a n) (o'.pow x n) := by
  unfold Ops.pow
  exact h.prod (by induction n with
    | zero => exact .nil
    | succ n ih => exact .cons ha ih)

theorem Resp.evalTerms (ts : List (ℤ × ℕ × ℕ)) {L k : α} {L' k' : β} (hL : r L L') (hk : r k k') :
    r (o.evalTerms ts L k) (o'.evalTerms ts L' k') :=
  h.sum (forall₂_map _ fun _ _ => h.mul (h.int _) (h.mul (h.pow hL _) (h.pow hk _)))

include hP

theorem rp_famE : RP r (famE o P) (famE o' Q) :=
  ⟨hP.1, h.mul (h.int 2) hP.2.1,
    h.sub (h.sub (h.mul hP.2.1 hP.2.2.2) (h.mul (h.int 2) hP.2.1)) (h.int 1), hP.2.2.2⟩

theorem rp_famO : RP r (famO o P) (famO o' Q) :=
  ⟨hP.1, hP.2.1, h.sub (h.sub (h.mul hP.2.1 hP.2.2.2) hP.2.1) (h.int 1),
    h.mul (h.int 2) hP.2.2.2⟩

omit hP in
theorem formR0_rel {P : Par α} {Q : Par β} (hP : RP r P Q) : r (formR0 o P) (formR0 o' Q) := by
  obtain ⟨-, hL, -, hk⟩ := hP
  exact h.mul (h.int _) (h.prod (.cons hL (.cons hL (.cons hk (.cons hk
    (.cons (h.pow (h.add hL (h.int 1)) 8) (.cons (h.pow (h.add hL (h.int 2)) 3)
      (.cons (h.prod (forall₂_map _ fun _ _ => h.add hk (h.int _)))
        (.cons (h.evalTerms _ hL hk) .nil)))))))))

theorem check_rel :
    r (check o P).1 (check o' Q).1 ∧ r (check o P).2.1 (check o' Q).2.1 ∧
      r (check o P).2.2 (check o' Q).2.2 := by
  have hp := pole_rel h hP
  have hE := pole_rel h (rp_famE h hP)
  have hO := pole_rel h (rp_famO h hP)
  obtain ⟨hT0, hL, hj, hk⟩ := hP
  have hT : r (formT o P) (formT o' Q) :=
    h.sub (h.sub (h.sub (h.mul hL hk) (h.mul (h.int 2) hL)) (h.mul (h.int 2) hj)) (h.int 2)
  have hB : r (formB o P) (formB o' Q) :=
    h.add (h.mul (h.sub hk (h.int 1)) (h.add (h.sub (h.mul (h.mul hL hL) hk)
      (h.mul (h.int 4) (h.mul hL hj))) (h.mul (h.int 4) hL)))
      (h.mul (h.int 4) (h.mul hj (h.sub hj (h.int 1))))
  have h0 : r (form0 o P) (form0 o' Q) :=
    h.mul (h.int _) (h.prod (.cons hL (.cons hk (.cons (h.pow (h.add hL (h.int 1)) 8)
      (.cons (h.pow (h.add hL (h.int 2)) 2)
        (.cons (h.prod (forall₂_map _ fun _ _ => h.add hk (h.int _)))
          (.cons (h.neg hT) (.cons hB .nil))))))))
  exact ⟨h.sub hp.1 h0,
    h.sub (h.mul (h.int 32) hE.2) (formR0_rel h (rp_famE h ⟨hT0, hL, hj, hk⟩)),
    h.sub (h.mul (h.int 32) hO.2) (formR0_rel h (rp_famO h ⟨hT0, hL, hj, hk⟩))⟩

end Rel

/-! ## Instances -/

/-- The operations of a commutative ring. -/
def ringOps (R : Type*) [CommRing R] : Ops R := ⟨(· + ·), (· * ·), (- ·), fun c => (c : R)⟩

/-- Ring homomorphisms respect the operations (naturality). -/
theorem resp_hom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    Resp (ringOps R) (ringOps S) (fun a b => φ a = b) where
  add ha hb := by simp [ringOps, ← ha, ← hb]
  mul ha hb := by simp [ringOps, ← ha, ← hb]
  neg ha := by simp [ringOps, ← ha]
  int c := by simp [ringOps]

/-- `max` on `Option ℕ` (with `none` as `−∞`). -/
def omax : Option ℕ → Option ℕ → Option ℕ
  | none, b => b
  | some x, none => some x
  | some x, some y => some (max x y)

/-- `+` on `Option ℕ` (with `none` as `−∞`). -/
def oadd : Option ℕ → Option ℕ → Option ℕ
  | some x, some y => some (x + y)
  | _, _ => none

/-- Max-plus operations: degree bounds. -/
def bdOps : Ops (Option ℕ) := ⟨omax, oadd, id, fun c => if c = 0 then none else some 0⟩

/-- Integer polynomials in `L, j, k`. -/
abbrev MP := MvPolynomial (Fin 3) ℤ

/-- `p = 0`, or the degree of `p` in the variable `i` is at most `b`. -/
def RDeg (i : Fin 3) (p : MP) (b : Option ℕ) : Prop := p = 0 ∨ ∃ n, b = some n ∧ p.degreeOf i ≤ n

theorem resp_deg (i : Fin 3) : Resp (ringOps MP) bdOps (RDeg i) where
  add := by
    intro a b x y ha hb
    change RDeg i (a + b) (omax x y)
    rcases ha with rfl | ⟨n, rfl, hn⟩
    · rw [zero_add]
      rcases hb with rfl | ⟨m, rfl, hm⟩
      · exact Or.inl rfl
      · cases x with
        | none => exact Or.inr ⟨m, rfl, hm⟩
        | some x => exact Or.inr ⟨max x m, rfl, hm.trans (le_max_right _ _)⟩
    · rcases hb with rfl | ⟨m, rfl, hm⟩
      · rw [add_zero]
        cases y with
        | none => exact Or.inr ⟨n, rfl, hn⟩
        | some y => exact Or.inr ⟨max n y, rfl, hn.trans (le_max_left _ _)⟩
      · exact Or.inr ⟨max n m, rfl, (MvPolynomial.degreeOf_add_le i a b).trans (max_le_max hn hm)⟩
  mul := by
    intro a b x y ha hb
    change RDeg i (a * b) (oadd x y)
    rcases ha with rfl | ⟨n, rfl, hn⟩
    · exact Or.inl (zero_mul b)
    rcases hb with rfl | ⟨m, rfl, hm⟩
    · exact Or.inl (mul_zero a)
    exact Or.inr ⟨n + m, rfl, (MvPolynomial.degreeOf_mul_le i a b).trans (add_le_add hn hm)⟩
  neg := by
    intro a x ha
    change RDeg i (-a) x
    rcases ha with rfl | ⟨n, rfl, hn⟩
    · exact Or.inl neg_zero
    · exact Or.inr ⟨n, rfl, by rwa [MvPolynomial.degreeOf_neg]⟩
  int := by
    intro c
    change RDeg i (c : MP) (if c = 0 then none else some 0)
    by_cases hc : c = 0
    · exact Or.inl (by simp [hc])
    · refine Or.inr ⟨0, by simp [hc], ?_⟩
      rw [← map_intCast (MvPolynomial.C : ℤ →+* MP), MvPolynomial.degreeOf_C]

end PlasmaLean.Fields.PoleJet

