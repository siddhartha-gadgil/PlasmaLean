/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Forall2

/-!
# The pole-jet pipeline (note §13–15, the core of Q-40)

A homogeneous polynomial `f` of degree `D` and azimuthal mode `μ` is `w^μ z^(D−μ) φ(u)` with
`w = x + i y`, `u = w w̄ / z²`, and `φ(u) = f(1, u, 1)` in the coordinates `(w, w̄, z)`. Products
multiply `φ`, and by Euler's identity and the mode identity `w f_w − w̄ f_w̄ = μ f`,
`∂_w̄ ↦ φ'`, `∂_w ↦ μ φ + u φ'`, `∂_z ↦ (D − μ) φ − 2 u φ'`. A *dual jet* also carries the
`τ`-linear part of a family, of degree `D − j` and mode `μ + k`.

The computation is written over an **operations record** `Ops α` (addition, multiplication,
negation, integer constants) with the parameters `L, j, k` as elements of `α`, on coefficient
lists truncated at `T` terms. The constants are scaled so that everything is integral.
**Parametricity** (`pole_rel`): any relation that respects the operations is respected by the
whole computation. With ring operations and `φ a = b` this is naturality under ring
homomorphisms; with max-plus operations on `Option ℕ` it gives degree bounds.

Part of Q-40 (N-219).
-/

@[expose] public section

namespace PlasmaLean.Fields.PoleJet

/-- Ring-like operations. -/
structure Ops (α : Type*) where
  add : α → α → α
  mul : α → α → α
  neg : α → α
  int : ℤ → α

namespace Ops

variable {α : Type*} (o : Ops α)

def sub (a b : α) : α := o.add a (o.neg b)
def sum (l : List α) : α := l.foldr o.add (o.int 0)
def prod (l : List α) : α := l.foldr o.mul (o.int 1)

/-- The `n`-th coefficient of a coefficient list. -/
def cf (p : List α) (n : ℕ) : α := p.getD n (o.int 0)

/-- Truncated product of coefficient lists. -/
def conv (T : ℕ) (p q : List α) : List α :=
  (List.range T).map fun n =>
    o.sum ((List.range (n + 1)).map fun i => o.mul (o.cf p i) (o.cf q (n - i)))

/-- `φ'`, truncated. -/
def dvt (T : ℕ) (p : List α) : List α :=
  (List.range T).map fun n => o.mul (o.int (n + 1 : ℕ)) (o.cf p (n + 1))

/-- `u φ'`. -/
def udvt (T : ℕ) (p : List α) : List α :=
  (List.range T).map fun n => o.mul (o.int (n : ℕ)) (o.cf p n)

def addL (p q : List α) : List α := List.zipWith o.add p q
def smulL (c : α) (p : List α) : List α := p.map (o.mul c)

end Ops

/-- The parameters `L`, `j`, `k` and the truncation order. -/
structure Par (α : Type*) where
  T : ℕ
  L : α
  j : α
  k : α

/-- A dual jet: degree `D`, mode `μ`, base coefficients `a`, `τ`-coefficients `b` (of degree
`D − j` and mode `μ + k`). -/
structure DJ (α : Type*) where
  D : α
  μ : α
  a : List α
  b : List α

/-- Vectors of dual jets in the components `(+, −, z)`. -/
abbrev DV (α : Type*) := DJ α × DJ α × DJ α

variable {α : Type*} (o : Ops α) (P : Par α)

def mul (f g : DJ α) : DJ α :=
  ⟨o.add f.D g.D, o.add f.μ g.μ, o.conv P.T f.a g.a,
    o.addL (o.conv P.T f.a g.b) (o.conv P.T f.b g.a)⟩

def add (f g : DJ α) : DJ α := ⟨f.D, f.μ, o.addL f.a g.a, o.addL f.b g.b⟩

def scal (c : α) (f : DJ α) : DJ α := ⟨f.D, f.μ, o.smulL c f.a, o.smulL c f.b⟩

def dwb (f : DJ α) : DJ α :=
  ⟨o.sub f.D (o.int 1), o.add f.μ (o.int 1), o.dvt P.T f.a, o.dvt P.T f.b⟩

def dw (f : DJ α) : DJ α :=
  ⟨o.sub f.D (o.int 1), o.sub f.μ (o.int 1), o.addL (o.smulL f.μ f.a) (o.udvt P.T f.a),
    o.addL (o.smulL (o.add f.μ P.k) f.b) (o.udvt P.T f.b)⟩

def dz (f : DJ α) : DJ α :=
  ⟨o.sub f.D (o.int 1), f.μ,
    o.addL (o.smulL (o.sub f.D f.μ) f.a) (o.smulL (o.int (-2)) (o.udvt P.T f.a)),
    o.addL (o.smulL (o.sub (o.sub f.D P.j) (o.add f.μ P.k)) f.b)
      (o.smulL (o.int (-2)) (o.udvt P.T f.b))⟩

/-- The gradient `(2 ∂_w̄, 2 ∂_w, ∂_z)`. -/
def grad (f : DJ α) : DV α :=
  (scal o (o.int 2) (dwb o P f), scal o (o.int 2) (dw o P f), dz o P f)

/-- Twice the dot product: `V₊ W₋ + V₋ W₊ + 2 V_z W_z`. -/
def dot2 (V W : DV α) : DJ α :=
  add o (add o (mul o P V.1 W.2.1) (mul o P V.2.1 W.1)) (scal o (o.int 2) (mul o P V.2.2 W.2.2))

/-- `S = w w̄ + z²`: degree 2, mode 0, `φ = 1 + u`. -/
def sq : DJ α := ⟨o.int 2, o.int 0, [o.int 1, o.int 1], []⟩

/-- The position vector `(w, w̄, z)`. -/
def xv : DV α :=
  (⟨o.int 1, o.int 1, [o.int 1], []⟩, ⟨o.int 1, o.int (-1), [o.int 0, o.int 1], []⟩,
    ⟨o.int 1, o.int 0, [o.int 1], []⟩)

/-- `S ∇F − e F x`. -/
def hgrad (e : α) (F : DJ α) : DV α :=
  (add o (mul o P (sq o) (grad o P F).1) (scal o (o.int (-1)) (mul o P (scal o e F) (xv o).1)),
    add o (mul o P (sq o) (grad o P F).2.1)
      (scal o (o.int (-1)) (mul o P (scal o e F) (xv o).2.1)),
    add o (mul o P (sq o) (grad o P F).2.2)
      (scal o (o.int (-1)) (mul o P (scal o e F) (xv o).2.2)))

/-- The triple determinant in the `(+, −, z)` components (the Cartesian one times `−2i`). -/
def det3 (a b c : DV α) : DJ α :=
  add o (add o
      (mul o P a.1 (add o (mul o P b.2.1 c.2.2) (scal o (o.int (-1)) (mul o P b.2.2 c.2.1))))
      (scal o (o.int (-1))
        (mul o P a.2.1 (add o (mul o P b.1 c.2.2) (scal o (o.int (-1)) (mul o P b.2.2 c.1))))))
    (mul o P a.2.2 (add o (mul o P b.1 c.2.1) (scal o (o.int (-1)) (mul o P b.2.1 c.1))))

/-- Coefficients `(−1)^m ∏_{i<m} (D−μ−2i)(D−μ−2i−1) · ∏_{m<i≤T} 4 i (μ+i)` of the harmonic
polynomial of degree `D` and mode `μ`, scaled to be integral. -/
def harmCoeffs (D μ : α) : List α :=
  (List.range P.T).map fun m =>
    o.mul (o.int ((-1) ^ m))
      (o.mul (o.prod ((List.range m).map fun i =>
          o.mul (o.sub (o.sub D μ) (o.int (2 * i))) (o.sub (o.sub D μ) (o.int (2 * i + 1)))))
        (o.prod ((List.range (P.T - m)).map fun i =>
          o.mul (o.int (4 * (m + 1 + i : ℕ))) (o.add μ (o.int (m + 1 + i : ℕ))))))

/-- `T! (1 + u)^j`, truncated. -/
def sPowCoeffs : List α :=
  (List.range P.T).map fun i =>
    o.mul (o.prod ((List.range i).map fun t => o.sub P.j (o.int t)))
      (o.int ((List.range (P.T - i)).map fun t => ((i + 1 + t : ℕ) : ℤ)).prod)

/-- The scaled `S^j ∇Φ₀`-part with the `∇Ψ`-part as a dual vector. -/
def vField : DV α :=
  let d := o.add P.L P.j
  let H0 : DJ α := ⟨P.L, o.int 0, harmCoeffs o P P.L (o.int 0), []⟩
  let F : DJ α := ⟨o.add d P.j, o.int 0, [], harmCoeffs o P d P.k⟩
  let S : DJ α := ⟨o.mul (o.int 2) P.j, o.int 0, sPowCoeffs o P, []⟩
  let V0 := hgrad o P (o.add (o.mul (o.int 2) P.L) (o.int 1)) H0
  let V1 := hgrad o P (o.add (o.mul (o.int 2) d) (o.int 1)) F
  (⟨V1.1.D, V1.1.μ, (mul o P S V0.1).a, V1.1.b⟩,
    ⟨V1.2.1.D, V1.2.1.μ, (mul o P S V0.2.1).a, V1.2.1.b⟩,
    ⟨V1.2.2.D, V1.2.2.μ, (mul o P S V0.2.2).a, V1.2.2.b⟩)

/-- The rank numerator as a dual jet (`E = 2(L + j) + 3`). -/
def detJet : DJ α :=
  let V := vField o P
  let E := o.add (o.mul (o.int 2) (o.add P.L P.j)) (o.int 3)
  let gq := hgrad o P (o.mul (o.int 2) E) (dot2 o P V V)
  let gp := hgrad o P (o.add (o.mul (o.int 3) E) (o.int 2)) (dot2 o P V gq)
  let gw := hgrad o P (o.add (o.mul (o.int 4) E) (o.int 4)) (dot2 o P V gp)
  det3 o P gq gp gw

/-- The pole coefficients `(c₀, c₁)` of the `τ`-linear part of the rank numerator. -/
def pole : α × α := (o.cf (detJet o P).b 0, o.cf (detJet o P).b 1)

/-! ## Parametricity -/

/-- A relation respecting the operations. -/
structure Resp {β : Type*} (o : Ops α) (o' : Ops β) (r : α → β → Prop) : Prop where
  add : ∀ {a b x y}, r a x → r b y → r (o.add a b) (o'.add x y)
  mul : ∀ {a b x y}, r a x → r b y → r (o.mul a b) (o'.mul x y)
  neg : ∀ {a x}, r a x → r (o.neg a) (o'.neg x)
  int : ∀ c, r (o.int c) (o'.int c)

section Rel

variable {β : Type*} {o} {o' : Ops β} {r : α → β → Prop} (h : Resp o o' r)
include h

theorem Resp.sub {a b x y} (ha : r a x) (hb : r b y) : r (o.sub a b) (o'.sub x y) :=
  h.add ha (h.neg hb)

theorem Resp.sum {l : List α} {m : List β} (hl : List.Forall₂ r l m) :
    r (o.sum l) (o'.sum m) := by
  induction hl with
  | nil => exact h.int 0
  | cons hab _ ih => exact h.add hab ih

theorem Resp.prod {l : List α} {m : List β} (hl : List.Forall₂ r l m) :
    r (o.prod l) (o'.prod m) := by
  induction hl with
  | nil => exact h.int 1
  | cons hab _ ih => exact h.mul hab ih

theorem Resp.cf {p : List α} {q : List β} (hp : List.Forall₂ r p q) (n : ℕ) :
    r (o.cf p n) (o'.cf q n) := by
  induction hp generalizing n with
  | nil => exact h.int 0
  | cons hab _ ih =>
    cases n with
    | zero => exact hab
    | succ n => exact ih n

omit h in
theorem forall₂_map {γ : Type*} (l : List γ) {f : γ → α} {g : γ → β}
    (hfg : ∀ x ∈ l, r (f x) (g x)) : List.Forall₂ r (l.map f) (l.map g) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih =>
    exact List.Forall₂.cons (hfg a (by simp)) (ih fun x hx => hfg x (by simp [hx]))

theorem Resp.conv (T : ℕ) {p p' : List α} {q q' : List β} (hp : List.Forall₂ r p q)
    (hp' : List.Forall₂ r p' q') : List.Forall₂ r (o.conv T p p') (o'.conv T q q') :=
  forall₂_map _ fun _ _ => h.sum (forall₂_map _ fun _ _ => h.mul (h.cf hp _) (h.cf hp' _))

theorem Resp.dvt (T : ℕ) {p : List α} {q : List β} (hp : List.Forall₂ r p q) :
    List.Forall₂ r (o.dvt T p) (o'.dvt T q) :=
  forall₂_map _ fun _ _ => h.mul (h.int _) (h.cf hp _)

theorem Resp.udvt (T : ℕ) {p : List α} {q : List β} (hp : List.Forall₂ r p q) :
    List.Forall₂ r (o.udvt T p) (o'.udvt T q) :=
  forall₂_map _ fun _ _ => h.mul (h.int _) (h.cf hp _)

theorem Resp.addL {p p' : List α} {q q' : List β} (hp : List.Forall₂ r p q)
    (hp' : List.Forall₂ r p' q') : List.Forall₂ r (o.addL p p') (o'.addL q q') := by
  induction hp generalizing p' q' with
  | nil => cases hp' <;> exact List.Forall₂.nil
  | cons hab _ ih =>
    cases hp' with
    | nil => exact List.Forall₂.nil
    | cons hxy ht => exact List.Forall₂.cons (h.add hab hxy) (ih ht)

theorem Resp.smulL {c : α} {c' : β} (hc : r c c') {p : List α} {q : List β}
    (hp : List.Forall₂ r p q) : List.Forall₂ r (o.smulL c p) (o'.smulL c' q) := by
  induction hp with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih => exact List.Forall₂.cons (h.mul hc hab) ih

end Rel

/-- Related dual jets. -/
def RJ {β : Type*} (r : α → β → Prop) (f : DJ α) (g : DJ β) : Prop :=
  r f.D g.D ∧ r f.μ g.μ ∧ List.Forall₂ r f.a g.a ∧ List.Forall₂ r f.b g.b

/-- Related dual vectors. -/
def RV {β : Type*} (r : α → β → Prop) (V : DV α) (W : DV β) : Prop :=
  RJ r V.1 W.1 ∧ RJ r V.2.1 W.2.1 ∧ RJ r V.2.2 W.2.2

/-- Related parameters. -/
def RP {β : Type*} (r : α → β → Prop) (P : Par α) (Q : Par β) : Prop :=
  P.T = Q.T ∧ r P.L Q.L ∧ r P.j Q.j ∧ r P.k Q.k

section RelJet

variable {β : Type*} {o} {o' : Ops β} {r : α → β → Prop} (h : Resp o o' r) {P} {Q : Par β}
  (hP : RP r P Q)
include h hP

theorem rj_mul {f g : DJ α} {f' g' : DJ β} (hf : RJ r f f') (hg : RJ r g g') :
    RJ r (mul o P f g) (mul o' Q f' g') := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  obtain ⟨g1, g2, g3, g4⟩ := hg
  refine ⟨h.add h1 g1, h.add h2 g2, ?_, ?_⟩
  · rw [mul, mul, hP.1]; exact h.conv _ h3 g3
  · rw [mul, mul, hP.1]; exact h.addL (h.conv _ h3 g4) (h.conv _ h4 g3)

omit hP in
theorem rj_add {f g : DJ α} {f' g' : DJ β} (hf : RJ r f f') (hg : RJ r g g') :
    RJ r (add o f g) (add o' f' g') :=
  ⟨hf.1, hf.2.1, h.addL hf.2.2.1 hg.2.2.1, h.addL hf.2.2.2 hg.2.2.2⟩

omit hP in
theorem rj_scal {c : α} {c' : β} (hc : r c c') {f : DJ α} {f' : DJ β} (hf : RJ r f f') :
    RJ r (scal o c f) (scal o' c' f') :=
  ⟨hf.1, hf.2.1, h.smulL hc hf.2.2.1, h.smulL hc hf.2.2.2⟩

theorem rv_grad {f : DJ α} {f' : DJ β} (hf : RJ r f f') : RV r (grad o P f) (grad o' Q f') := by
  obtain ⟨hT, -, hj, hk⟩ := hP
  obtain ⟨h1, h2, h3, h4⟩ := hf
  refine ⟨rj_scal h (h.int 2) ⟨h.sub h1 (h.int 1), h.add h2 (h.int 1), ?_, ?_⟩,
    rj_scal h (h.int 2) ⟨h.sub h1 (h.int 1), h.sub h2 (h.int 1), ?_, ?_⟩,
    ⟨h.sub h1 (h.int 1), h2, ?_, ?_⟩⟩ <;> simp only [dwb, dw, dz, grad] <;> rw [← hT]
  · exact h.dvt _ h3
  · exact h.dvt _ h4
  · exact h.addL (h.smulL h2 h3) (h.udvt _ h3)
  · exact h.addL (h.smulL (h.add h2 hk) h4) (h.udvt _ h4)
  · exact h.addL (h.smulL (h.sub h1 h2) h3) (h.smulL (h.int _) (h.udvt _ h3))
  · exact h.addL (h.smulL (h.sub (h.sub h1 hj) (h.add h2 hk)) h4)
      (h.smulL (h.int _) (h.udvt _ h4))

theorem rj_dot2 {V W : DV α} {V' W' : DV β} (hV : RV r V V') (hW : RV r W W') :
    RJ r (dot2 o P V W) (dot2 o' Q V' W') :=
  rj_add h (rj_add h (rj_mul h hP hV.1 hW.2.1) (rj_mul h hP hV.2.1 hW.1))
    (rj_scal h (h.int 2) (rj_mul h hP hV.2.2 hW.2.2))

omit hP in
theorem rj_sq : RJ r (sq o) (sq o') :=
  ⟨h.int 2, h.int 0, .cons (h.int 1) (.cons (h.int 1) .nil), .nil⟩

omit hP in
theorem rv_xv : RV r (xv o) (xv o') :=
  ⟨⟨h.int 1, h.int 1, .cons (h.int 1) .nil, .nil⟩,
    ⟨h.int 1, h.int (-1), .cons (h.int 0) (.cons (h.int 1) .nil), .nil⟩,
    ⟨h.int 1, h.int 0, .cons (h.int 1) .nil, .nil⟩⟩

theorem rv_hgrad {e : α} {e' : β} (he : r e e') {F : DJ α} {F' : DJ β} (hF : RJ r F F') :
    RV r (hgrad o P e F) (hgrad o' Q e' F') := by
  have hg := rv_grad h hP hF
  have hx := rv_xv h
  have hs := rj_sq h
  have hsF := rj_scal h he hF
  exact ⟨rj_add h (rj_mul h hP hs hg.1) (rj_scal h (h.int _) (rj_mul h hP hsF hx.1)),
    rj_add h (rj_mul h hP hs hg.2.1) (rj_scal h (h.int _) (rj_mul h hP hsF hx.2.1)),
    rj_add h (rj_mul h hP hs hg.2.2) (rj_scal h (h.int _) (rj_mul h hP hsF hx.2.2))⟩

theorem rj_det3 {a b c : DV α} {a' b' c' : DV β} (ha : RV r a a') (hb : RV r b b')
    (hc : RV r c c') : RJ r (det3 o P a b c) (det3 o' Q a' b' c') := by
  exact rj_add h (rj_add h (rj_mul h hP ha.1 (rj_add h (rj_mul h hP hb.2.1 hc.2.2)
        (rj_scal h (h.int (-1)) (rj_mul h hP hb.2.2 hc.2.1))))
      (rj_scal h (h.int (-1)) (rj_mul h hP ha.2.1 (rj_add h (rj_mul h hP hb.1 hc.2.2)
        (rj_scal h (h.int (-1)) (rj_mul h hP hb.2.2 hc.1))))))
    (rj_mul h hP ha.2.2 (rj_add h (rj_mul h hP hb.1 hc.2.1)
      (rj_scal h (h.int (-1)) (rj_mul h hP hb.2.1 hc.1))))

theorem forall₂_harm {D μ : α} {D' μ' : β} (hD : r D D') (hμ : r μ μ') :
    List.Forall₂ r (harmCoeffs o P D μ) (harmCoeffs o' Q D' μ') := by
  rw [harmCoeffs, harmCoeffs, hP.1]
  exact forall₂_map _ fun m _ => h.mul (h.int _) (h.mul
    (h.prod (forall₂_map _ fun _ _ =>
      h.mul (h.sub (h.sub hD hμ) (h.int _)) (h.sub (h.sub hD hμ) (h.int _))))
    (h.prod (forall₂_map _ fun _ _ => h.mul (h.int _) (h.add hμ (h.int _)))))

theorem forall₂_sPow : List.Forall₂ r (sPowCoeffs o P) (sPowCoeffs o' Q) := by
  rw [sPowCoeffs, sPowCoeffs, hP.1]
  exact forall₂_map _ fun _ _ =>
    h.mul (h.prod (forall₂_map _ fun _ _ => h.sub hP.2.2.1 (h.int _))) (h.int _)

theorem rv_vField : RV r (vField o P) (vField o' Q) := by
  have hL := hP.2.1
  have hj := hP.2.2.1
  have hk := hP.2.2.2
  have hd := h.add hL hj
  have H0 : RJ r ⟨P.L, o.int 0, harmCoeffs o P P.L (o.int 0), []⟩
      ⟨Q.L, o'.int 0, harmCoeffs o' Q Q.L (o'.int 0), []⟩ :=
    ⟨hL, h.int 0, forall₂_harm h hP hL (h.int 0), .nil⟩
  have F : RJ r ⟨o.add (o.add P.L P.j) P.j, o.int 0, [], harmCoeffs o P (o.add P.L P.j) P.k⟩
      ⟨o'.add (o'.add Q.L Q.j) Q.j, o'.int 0, [], harmCoeffs o' Q (o'.add Q.L Q.j) Q.k⟩ :=
    ⟨h.add hd hj, h.int 0, .nil, forall₂_harm h hP hd hk⟩
  have S : RJ r ⟨o.mul (o.int 2) P.j, o.int 0, sPowCoeffs o P, []⟩
      ⟨o'.mul (o'.int 2) Q.j, o'.int 0, sPowCoeffs o' Q, []⟩ :=
    ⟨h.mul (h.int 2) hj, h.int 0, forall₂_sPow h hP, .nil⟩
  have V0 := rv_hgrad h hP (h.add (h.mul (h.int 2) hL) (h.int 1)) H0
  have V1 := rv_hgrad h hP (h.add (h.mul (h.int 2) hd) (h.int 1)) F
  exact ⟨⟨V1.1.1, V1.1.2.1, (rj_mul h hP S V0.1).2.2.1, V1.1.2.2.2⟩,
    ⟨V1.2.1.1, V1.2.1.2.1, (rj_mul h hP S V0.2.1).2.2.1, V1.2.1.2.2.2⟩,
    ⟨V1.2.2.1, V1.2.2.2.1, (rj_mul h hP S V0.2.2).2.2.1, V1.2.2.2.2.2⟩⟩

theorem rj_detJet : RJ r (detJet o P) (detJet o' Q) := by
  have hV := rv_vField h hP
  have hE := h.add (h.mul (h.int 2) (h.add hP.2.1 hP.2.2.1)) (h.int 3)
  have gq := rv_hgrad h hP (h.mul (h.int 2) hE) (rj_dot2 h hP hV hV)
  have gp := rv_hgrad h hP (h.add (h.mul (h.int 3) hE) (h.int 2)) (rj_dot2 h hP hV gq)
  have gw := rv_hgrad h hP (h.add (h.mul (h.int 4) hE) (h.int 4)) (rj_dot2 h hP hV gp)
  exact rj_det3 h hP gq gp gw

/-- **Parametricity of the pole coefficients.** -/
theorem pole_rel : r (pole o P).1 (pole o' Q).1 ∧ r (pole o P).2 (pole o' Q).2 :=
  ⟨h.cf (rj_detJet h hP).2.2.2 0, h.cf (rj_detJet h hP).2.2.2 1⟩

end RelJet

end PlasmaLean.Fields.PoleJet
