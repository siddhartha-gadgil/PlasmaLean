/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.DommaschkHornerFast
public import PlasmaLean.Design.DommaschkDyadicHorner

/-!
# Integer Horner runs from one kernel check

A run `DommaschkDyadicHorner.Run x ms out` stores every intermediate model and proves each step
`MulAdd a x q v` by one closed integer inequality (`Fits`). The generator chose every `v` as the
rounded step of `Fast`: the product `a·x` floored at `2^bits` to `F.degree + 1` coefficients,
with the floor remainders, the dropped coefficients and the input radii charged to the radius
(rounded up), plus `q` exactly; that is `iaddExact (imul F a x) q`.

`fits_round` proves that this rounded step always satisfies `Fits`. So the run is the packed
Horner run of `DommaschkHornerFast.checkRun` (one kernel evaluation on `Nat` numerators, only
the final model compared with the published one), read as a `DommaschkDyadicHorner.Run`.
No intermediate model is stated and no `Fits` inequality is evaluated.

`run_of_check` gives `Run x ms out` from `checkRun bits x ms out = true`, and
`mulAdd_of_check` gives one `MulAdd a x q v` (the `channel_cons` steps) from
`checkMulAdd bits x a q v = true`. The run uses the degree `x.poly.length - 1` of `x`, the
single step the larger degree of `x` and `a`; this is the generator's choice for all 582,023
run steps and 13,853 channel steps of the old library. For any format, `run_of_checkF` and
`mulAdd_of_checkStep` take the `Fast` checks directly.

**Sanity.** `run_fixture`: `(1·x + 1/4)·x - 1/2 = -1/8` at `x = 1/2`.
-/

@[expose] public section
namespace PlasmaLean.Design.DommaschkDyadicHornerFast

open Certificates.TrajectoryTaylorModel (Model ofDyadic)
open Certificates.DyadicHornerStep
open DommaschkBounceTaylor (Format)
open DommaschkBounceTaylor.Fast

/-! ## The rounded step satisfies `Fits` -/

theorem zadd_eq_plus : ∀ p q : List ℤ, zadd p q = plus p q
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: p, b :: q => by rw [zadd, plus, zadd_eq_plus p q, Int.add_def]

theorem zscale_eq_times (c : ℤ) (p : List ℤ) : zscale c p = times c p := zscale_eq_map c p

theorem zmul_eq_convolution : ∀ p q : List ℤ, zmul p q = convolution p q
  | [], _ => rfl
  | a :: p, q => by
    rw [zmul, convolution, zadd_eq_plus, zscale_eq_times, zmul_eq_convolution p q]

theorem zabs1_eq_magnitude : ∀ p : List ℤ, zabs1 p = magnitude p
  | [] => rfl
  | a :: p => by rw [zabs1, magnitude, zabs_eq, zabs1_eq_magnitude p, Int.add_def]

theorem getD_plus : ∀ (p q : List ℤ) (i : ℕ),
    (plus p q).getD i 0 = p.getD i 0 + q.getD i 0
  | [], q, i => by simp [plus]
  | a :: p, [], i => by simp [plus]
  | a :: p, b :: q, 0 => by simp [plus]
  | a :: p, b :: q, i + 1 => by
    rw [plus, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, getD_plus p q i]

theorem getD_times (c : ℤ) : ∀ (p : List ℤ) (i : ℕ), (times c p).getD i 0 = c * p.getD i 0
  | [], i => by simp [times]
  | a :: p, 0 => by simp [times]
  | a :: p, i + 1 => by simpa [times] using getD_times c p i

theorem magnitude_eq_zero : ∀ {p : List ℤ}, (∀ i, p.getD i 0 = 0) → magnitude p = 0
  | [], _ => rfl
  | a :: p, h => by
    have h0 := h 0
    simp only [List.getD_cons_zero] at h0
    rw [magnitude, h0, magnitude_eq_zero fun i => by simpa using h (i + 1)]
    rfl

/-- Lists with the same coefficients up to trailing zeros have the same mass. -/
theorem magnitude_congr : ∀ {p q : List ℤ}, (∀ i, p.getD i 0 = q.getD i 0) →
    magnitude p = magnitude q
  | [], q, h => (magnitude_eq_zero fun i => by simpa using (h i).symm).symm
  | a :: p, [], h => magnitude_eq_zero fun i => by simpa using h i
  | a :: p, b :: q, h => by
    have h0 := h 0
    simp only [List.getD_cons_zero] at h0
    rw [magnitude, magnitude, h0, magnitude_congr fun i => by simpa using h (i + 1)]

theorem plus_nil : ∀ p : List ℤ, plus p [] = p
  | [] => rfl
  | _ :: _ => rfl

/-- The floor remainders and dropped coefficients are exactly the mass `zloss`. -/
theorem magnitude_floor {T : ℤ} (hT : 0 < T) : ∀ (n : ℕ) (C : List ℤ),
    magnitude (plus C (times (-T) (zfloor T n C))) = zloss T n C
  | 0, C => by
    rw [zfloor, times, List.map_nil, plus_nil, zloss_zero, zabs1_eq_magnitude]
  | n + 1, [] => rfl
  | n + 1, c :: cs => by
    rw [zfloor, times, List.map_cons, plus, magnitude, ← times, magnitude_floor hT n cs, zloss,
      Int.add_def]
    congr 1
    have hm : Int.emod c T = c + -T * Int.ediv c T := by
      change c % T = c + -T * (c / T)
      rw [Int.emod_def]; ring
    rw [← hm]
    exact abs_of_nonneg (Int.emod_nonneg c hT.ne')

/-- The error polynomial of `C + T·(q - (P + q))` with `P` the floored head of `C` has exactly
the mass `zloss`. -/
theorem mass_round {T : ℤ} (hT : 0 < T) (n : ℕ) (C q : List ℤ) :
    magnitude (plus C (times T (plus q (times (-1) (plus (zfloor T n C) q))))) =
      zloss T n C :=
  (magnitude_congr fun i => by simp only [getD_plus, getD_times]; ring).trans
    (magnitude_floor hT n C)

/-- Rounding up: `M ≤ T · ⌈M / T⌉`. -/
theorem le_ceil {T : ℤ} (hT : 0 < T) (M : ℤ) : M ≤ T * Int.neg (Int.ediv (Int.neg M) T) := by
  have h := Int.ediv_mul_le (-M) hT.ne'
  change M ≤ T * -((-M) / T)
  rw [mul_neg, mul_comm]
  linarith

/-- **The rounded step `iaddExact (imul F a x) q` satisfies the integer test of `MulAdd`.** -/
theorem fits_round (F : Format) (a x q : IModel) :
    Fits F.bits a.coeffs x.coeffs q.coeffs (iaddExact (imul F a x) q).coeffs a.err x.err q.err
      (iaddExact (imul F a x) q).err := by
  have hT2 : Int.ofNat (Nat.pow 2 F.bits) = 2 ^ F.bits := by simp [Nat.pow_eq]
  have hT : (0 : ℤ) < 2 ^ F.bits := by positivity
  have hc := le_ceil hT (Int.add (Int.add (Int.mul a.err (Int.add (magnitude x.coeffs) x.err))
    (Int.mul x.err (magnitude a.coeffs)))
    (zloss (2 ^ F.bits) (F.degree + 1) (convolution a.coeffs x.coeffs)))
  unfold Fits errorPoly
  simp only [iaddExact, imul, ifit, hT2, zadd_eq_plus, zmul_eq_convolution, zabs1_eq_magnitude]
  rw [mass_round hT]
  simp only [Int.add_def, Int.mul_def] at hc ⊢
  linarith

/-! ## Runs and single steps -/

theorem steps_of_hsteps (F : Format) {X : PM} {x : IModel} (hX : Good F.bits X x) :
    ∀ {qs : List Model} {A : PM} {a : IModel} {out : Model}, Good F.bits A a →
      (hsteps F X A qs).ok = true → outBEq F.bits (hsteps F X A qs) out = true →
      DommaschkDyadicHorner.Steps (x.toModel F.bits) (a.toModel F.bits) qs out
  | [], A, a, out, hA, hok, hout => by
    simp only [hsteps] at hok hout
    rw [← outBEq_eq hout, (hA hok).2.1]
    exact .nil _
  | q :: qs, A, a, out, hA, hok, hout => by
    simp only [hsteps] at hok hout
    obtain ⟨-, -, hQ⟩ := pstep_ok (hsteps_ok hok)
    obtain ⟨q', gQ, rfl⟩ := ofModel_good hQ
    exact .cons (MulAdd.dyadic (fits_round F a x q'))
      (steps_of_hsteps F hX (pstep_good F hX hA gQ) hok hout)

/-- A run of `DommaschkDyadicHorner` from the packed check at any format. -/
theorem run_of_checkF {F : Format} {x : Model} {ms : List Model} {out : Model}
    (h : DommaschkHornerFast.checkRun F x ms out = true) :
    DommaschkDyadicHorner.Run x ms out := by
  cases ms with
  | nil => rw [← modelBEq_eq h]; exact .nil
  | cons a qs =>
    simp only [DommaschkHornerFast.checkRun, Bool.and_eq_true] at h
    obtain ⟨⟨hX, hok⟩, hout⟩ := h
    obtain ⟨x', gX, rfl⟩ := ofModel_good hX
    obtain ⟨a', gA, rfl⟩ := ofModel_good (hsteps_ok hok)
    exact .cons (steps_of_hsteps F gX gA hok hout)

/-- A single `MulAdd` from the packed step check at any format. -/
theorem mulAdd_of_checkStep {F : Format} {x a q v : Model} (h : checkStep F x a q v = true) :
    MulAdd a x q v := by
  simp only [checkStep, Bool.and_eq_true] at h
  obtain ⟨hA, hX, hQ⟩ := pstep_ok h.1
  obtain ⟨x', gX, rfl⟩ := ofModel_good hX
  obtain ⟨a', gA, rfl⟩ := ofModel_good hA
  obtain ⟨q', gQ, rfl⟩ := ofModel_good hQ
  rw [← outBEq_eq h.2, (pstep_good F gX gA gQ h.1).2.1]
  exact MulAdd.dyadic (fits_round F a' x' q')

/-- The packed run at the degree of `x` (the generator keeps `x.poly.length` coefficients). -/
def checkRun (bits : ℕ) (x : Model) (ms : List Model) (out : Model) : Bool :=
  DommaschkHornerFast.checkRun ⟨x.poly.length - 1, bits⟩ x ms out

/-- The packed step at the larger degree of `x` and `a` (a channel step multiplies an
amplitude by a phase model of possibly lower degree). -/
def checkMulAdd (bits : ℕ) (x a q v : Model) : Bool :=
  checkStep ⟨max x.poly.length a.poly.length - 1, bits⟩ x a q v

/-- **An integer Horner run from one Boolean kernel fact.** -/
theorem run_of_check {bits : ℕ} {x : Model} {ms : List Model} {out : Model}
    (h : checkRun bits x ms out = true) : DommaschkDyadicHorner.Run x ms out :=
  run_of_checkF h

/-- **One integer multiply-add from one Boolean kernel fact.** -/
theorem mulAdd_of_check {bits : ℕ} {x a q v : Model} (h : checkMulAdd bits x a q v = true) :
    MulAdd a x q v :=
  mulAdd_of_checkStep h

/-! ## Sanity -/

/-- `x = 1/2`, coefficients `1, 1/4, -1/2`: the run `(1·x + 1/4)·x - 1/2 = -1/8`. -/
theorem run_fixture :
    DommaschkDyadicHorner.Run (ofDyadic 80 [2 ^ 79] 0)
      [ofDyadic 80 [2 ^ 80] 0, ofDyadic 80 [2 ^ 78] 0, ofDyadic 80 [-2 ^ 79] 0]
      (ofDyadic 80 [-2 ^ 77] 0) :=
  run_of_check (bits := 80) (by kernel_fact)

end PlasmaLean.Design.DommaschkDyadicHornerFast
