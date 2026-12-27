/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitRate

/-! # Dyadic descent from a single fractional square function -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open scoped fwdDiff


open Filter Topology Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {F : ℝ → E}


/-- Boundedness of shifts on each fixed finite stencil. -/
def StencilShift (F : ℝ → E) :=
  ∀ n a : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ∀ m : ℕ, m ≤ a →
    ‖Δ_[dyStep j] ^[n] F (m • dyStep j)‖ ≤ C * ‖Δ_[dyStep j] ^[n] F 0‖

private theorem double_step (k : ℕ) (F : ℝ → E) (t h : ℝ) {B : ℝ} (pB : 0 ≤ B)
    (bound : ∀ a : ℕ, a ≤ k → ‖Δ_[h] ^[k+1] F (t + a • h)‖ ≤ B) :
    ‖Δ_[2*h] ^[k] F t - ((2:ℝ)^k) • Δ_[h] ^[k] F t‖ ≤ ((2:ℝ)^k * k) * B := by
  induction k generalizing t F with
  | zero => simp
  | succ k ih =>
    let Z := Δ_[h] F
    let H (s : ℝ) := Δ_[2*h] ^[k] Z s - ((2:ℝ)^k) • Δ_[h] ^[k] Z s
    have eq : Δ_[2*h] F = (fun s => Z (s+h)) + Z := by
      funext s
      simp [Z,fwdDiff,two_mul,← add_assoc]
    rw [Function.iterate_succ_apply,eq,fwdDiff_iter_add,Pi.add_apply,fwdDiff_iter_comp_add,
      Function.iterate_succ_apply (f := Δ_[h]) (n := k) (x := F)]
    change ‖Δ_[2*h] ^[k] Z (t+h) + Δ_[2*h] ^[k] Z t -
      ((2:ℝ)^(k+1)) • Δ_[h] ^[k] Z t‖ ≤ _
    have e : Δ_[2*h] ^[k] Z (t+h) + Δ_[2*h] ^[k] Z t - ((2:ℝ)^(k+1)) • Δ_[h] ^[k] Z t =
        H (t+h) + H t + ((2:ℝ)^k) • Δ_[h] ^[k+1] Z t := by
      unfold H
      rw [Function.iterate_succ_apply',fwdDiff,pow_succ]
      module
    have z (a : ℕ) (ha : a ≤ k+1) : ‖Δ_[h] ^[k+1] Z (t+a • h)‖ ≤ B := by
      rw [Function.iterate_succ_apply] at bound
      exact bound a ha
    have a : ‖H (t+h)‖ ≤ (2^k * k) * B := by
      apply ih
      intro m hm
      simpa only [add_assoc,add_smul,one_smul,add_comm h] using z (m+1) (by omega)
    have b : ‖H t‖ ≤ (2^k * k) * B := ih Z t fun m hm => z m (by omega)
    have c : ‖Δ_[h] ^[k+1] Z t‖ ≤ B := by simpa using z 0 (by omega)
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add a b)) le_rfl).trans ?_)
    rw [norm_smul,Real.norm_of_nonneg (by positivity),pow_succ,Nat.cast_add,Nat.cast_one]
    nlinarith only [mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ (2:ℝ)^k),
      mul_nonneg (by positivity : 0 ≤ (2:ℝ)^k) pB]


omit [NormedSpace ℝ E] in
/-- Half-order square summability controls absolute sums after losing half an order. -/
theorem SquareSteps.absolute {x : ℕ → E} (hx : SquareSteps n x) :
    Summable (fun j : ℕ => ((2:ℝ)^j)^n * ‖x j‖) := by
  have hh : Summable (fun j : ℕ => (2:ℝ)⁻¹ ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  unfold SquareSteps at hx
  apply (hx.add hh).of_nonneg_of_le (by intros; positivity)
  intro j
  rw [inv_pow,pow_succ, mul_comm 2 n, pow_mul]
  let t := (2:ℝ)^j
  have p : 0 < t := by unfold t; positivity
  apply le_of_mul_le_mul_right _ p
  change t^n * ‖x j‖ * t ≤ ((t^n)^2 * t * ‖x j‖^2 + t⁻¹) * t
  rw [add_mul,inv_mul_cancel₀ p.ne']
  nlinarith only [sq_nonneg (t^n * ‖x j‖ * t - 1),sq_nonneg (t^n * ‖x j‖ * t)]

/-- Dyadic descent, using the shift estimate only at the order immediately above. -/
theorem StencilShift.lower (h : StencilShift F)
    (sq : SquareSteps n (fun j => Δ_[dyStep j] ^[n+1] F 0)) : AtOrder n F := by
  obtain ⟨C,c,b⟩ := h (n+1) n
  let f j := ((2:ℝ)^j)^n • Δ_[dyStep j] ^[n] F 0
  let g j := ((2:ℝ)^j)^n * ‖Δ_[dyStep j] ^[n+1] F 0‖
  have sg : Summable g := sq.absolute
  have s : Summable (fun j => dist (f j) (f (j+1))) := by
    apply ((summable_nat_add_iff 1).mpr sg |>.mul_left ((n:ℝ)*C)).of_nonneg_of_le
      (fun _ => dist_nonneg)
    intro j
    have a := double_step n F 0 (dyStep (j+1))
      (mul_nonneg c (norm_nonneg (Δ_[dyStep (j+1)] ^[n+1] F 0)))
      (fun k hk => by rw [zero_add]; exact b _ k hk)
    have e : 2 * dyStep (j+1) = dyStep j := by
      unfold dyStep
      rw [pow_succ,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (by norm_num),one_mul]
    rw [e] at a
    rw [dist_eq_norm]
    dsimp only [f,g]
    rw [pow_succ (2:ℝ) j, mul_pow,mul_smul,← smul_sub,norm_smul,
      Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ ((2:ℝ)^j)^n)).trans_eq
      (by ring)
  let B := ∑' j, dist (f j) (f (j+1))
  have p : 0 ≤ B := tsum_nonneg fun _ => dist_nonneg
  refine ⟨‖f 0‖ + B,by positivity,fun j => ?_⟩
  have a : dist (f 0) (f j) ≤ B := (dist_le_range_sum_dist f j).trans
    (s.sum_le_tsum _ (by intros; exact dist_nonneg))
  have r : ‖f j‖ ≤ ‖f 0‖ + B := by
    have r := norm_sub_norm_le (f j) (f 0)
    rw [dist_comm,dist_eq_norm] at a
    linarith
  unfold f at r
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at r
  rw [dyStep, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact r

/-- All integer rates below the fractional endpoint. -/
theorem StencilShift.orders (h : StencilShift F)
    (sq : SquareSteps n (fun j => Δ_[dyStep j] ^[n+1] F 0)) {k : ℕ} (hk : k ≤ n) :
    AtOrder k F :=
  Nat.decreasingInduction (motive := fun m _ => AtOrder m F)
    (fun _ _ ih => h.lower (StepRate.square ih)) (h.lower sq) hk
