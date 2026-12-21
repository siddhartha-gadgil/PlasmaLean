/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # Equal-current filament approximation for two winding sheets

A response includes all Biot–Savart factors except the signed current.
The index can include observation points, derivative indices and components.
The bounds here require Lipschitz dependence on the wire label, without
using analytic continuation or the exponential estimate in the note.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Coil

open MeasureTheory Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Label at the centre of panel j, with the label period normalized to one. -/
def label (N j : ℕ) : ℝ := (j + 1/2 : ℝ) / N

/-- Field response of N filaments carrying the same signed current A/N. -/
def wires (A : ℝ) (N : ℕ) (f : ℝ → E) :=
  ∑ j ∈ Finset.range N, (A / N) • f (label N j)

/-- Continuous sheet with the same total current. -/
def sheet (A : ℝ) (f : ℝ → E) := A • ∫ t in (0:ℝ)..1, f t

variable {N : ℕ} {L : NNReal} {f : ℝ → E}

private theorem panel (hN : 0 < N) (hf : LipschitzWith L f) (j : ℕ) :
    ‖(1 / N : ℝ) • f (label N j) -
      ∫ t in (j:ℝ)/N..(↑(j+1:ℕ):ℝ)/N, f t‖ ≤ (L:ℝ)/(2*N) * (1/N) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have h : (↑(j+1:ℕ):ℝ)/N - j/N = 1/N := by push_cast; ring
  rw [← h, ← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub intervalIntegrable_const (hf.continuous.intervalIntegrable _ _)]
  have hle : (j:ℝ)/N ≤ (↑(j+1:ℕ):ℝ)/N := sub_nonneg.mp (h.symm ▸ (by positivity : (0:ℝ) ≤ 1/N))
  rw [← abs_of_nonneg (sub_nonneg.mpr hle)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le hle] at hx
  apply (hf.norm_sub_le _ _).trans
  rw [Real.norm_eq_abs, div_eq_mul_one_div (L:ℝ)]
  apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
  rw [abs_le]
  have h1 : label N j - (1:ℝ)/(2*N) = j/N := by unfold label; ring
  have h2 : label N j + (1:ℝ)/(2*N) = (↑(j+1:ℕ):ℝ)/N := by unfold label; push_cast; ring
  constructor <;> linarith [hx.1, hx.2]

/-- A finite midpoint error bound for every signed current, also valid
for a nonperiodic response if each panel uses its midpoint. -/
theorem midpoint (hN : 0 < N) (hf : LipschitzWith L f) (A : ℝ) :
    ‖wires A N f - sheet A f‖ ≤ |A| * L / (2*N:ℝ) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun j : ℕ => (j:ℝ)/N) (n := N) (μ := volume)
    (fun _ _ => hf.continuous.intervalIntegrable _ _)
  rw [Nat.cast_zero, zero_div, div_self hn.ne'] at hsum
  unfold wires sheet
  rw [show A / (N:ℝ) = A * (1/N) by ring]
  simp_rw [mul_smul]
  rw [← Finset.smul_sum, ← smul_sub, norm_smul, Real.norm_eq_abs, ← hsum,
    ← Finset.sum_sub_distrib, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg A)
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (fun j _ => panel hN hf j)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact le_of_eq (by field_simp)

variable {I : Type*} {M : NNReal} {F G : I → ℝ → E}

/-- Two layers with possibly opposite currents. A common label count
bounds all outputs indexed by i, including any supplied field derivatives. -/
theorem two_layers (hN : 0 < N) (hf : ∀ i, LipschitzWith L (F i))
    (hg : ∀ i, LipschitzWith M (G i)) (A B : ℝ) (i : I) :
    ‖(wires A N (F i) + wires B N (G i)) - (sheet A (F i) + sheet B (G i))‖ ≤
      (|A| * L + |B| * M) / (2*N:ℝ) := by
  rw [add_sub_add_comm, add_div]
  exact (norm_add_le _ _).trans (add_le_add (midpoint hN (hf i) A) (midpoint hN (hg i) B))

/-- A single finite count works for the whole observation set. The sheet
reconstruction error and manufacturing perturbation can be nonzero.
No wire spacing or physical current budget is assumed. -/
theorem finite_tolerance {target : I → E} {A B err perturb tol : ℝ}
    (hf : ∀ i, LipschitzWith L (F i)) (hg : ∀ i, LipschitzWith M (G i))
    (fit : ∀ i, ‖sheet A (F i) + sheet B (G i) - target i‖ ≤ err)
    (margin : err + perturb < tol) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ actual : I → E,
      (∀ i, ‖actual i - (wires A n (F i) + wires B n (G i))‖ ≤ perturb) →
      ∀ i, ‖actual i - target i‖ < tol := by
  let cost := |A| * (L:ℝ) + |B| * (M:ℝ)
  have hc : 0 ≤ cost := by unfold cost; positivity
  have hm : 0 < tol - (err + perturb) := sub_pos.mpr margin
  obtain ⟨n₀, h₀⟩ := exists_nat_gt (cost / (2*(tol-(err+perturb))))
  have hpos : 0 < n₀ := by
    exact_mod_cast (lt_of_le_of_lt (by positivity) h₀ : (0:ℝ) < n₀)
  refine ⟨n₀,hpos,?_⟩
  intro n hn actual close i
  have hp := hpos.trans_le hn
  have hc' : cost / (2*(tol-(err+perturb))) < n :=
    h₀.trans_le (Nat.cast_le.mpr hn)
  have hratio : cost / (2*(n:ℝ)) < tol - (err+perturb) := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < 2*n)).mpr
    linarith [(div_lt_iff₀ (by positivity : (0:ℝ) < 2*(tol-(err+perturb)))).mp hc']
  let W := wires A n (F i) + wires B n (G i)
  let S := sheet A (F i) + sheet B (G i)
  have bound : ‖W - S‖ < tol - (err+perturb) :=
    (two_layers hp hf hg A B i).trans_lt hratio
  have triangle (x y z : E) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
    simpa only [dist_eq_norm] using dist_triangle x y z
  exact (triangle _ W _).trans_lt ((add_le_add (close i)
    ((triangle W S _).trans (add_le_add (le_refl ‖W - S‖) (fit i)))).trans_lt
      (by linarith))

/-- Constant wire responses are integrated exactly. In particular
circulation is preserved whenever the unit wire linking response is constant. -/
theorem exact_constant (hN : 0 < N) (A : ℝ) (e : E) :
    wires A N (fun _ => e) = sheet A (fun _ => e) := by
  have bound := midpoint hN (L := 0) (f := fun _ => e) (LipschitzWith.const e) A
  simpa [sub_eq_zero] using bound

end PlasmaLean.Circular.Coil
