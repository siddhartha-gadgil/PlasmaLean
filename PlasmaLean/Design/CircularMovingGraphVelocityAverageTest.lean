/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphVelocityAverage

/-! # Smooth reciprocal for the relativistic transport symbol -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Average
open Metric
open scoped ENNReal

open scoped ContDiff Topology
open Filter

/-- Smooth reciprocal exact outside the unit resonance interval. -/
def recip (x : ℝ) := x / (x^2 + smoothTransition (1-x^2))

theorem recip_smooth : ContDiff ℝ ∞ recip := by
  unfold recip
  refine contDiff_id.div ((contDiff_id.pow 2).add (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2)))) ?_
  intro x
  change x^2 + smoothTransition (1-x^2) ≠ 0
  by_cases hx : x = 0
  · simp [hx,smoothTransition.one_of_one_le]
  · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (smoothTransition.nonneg _)).ne'

theorem recip_eq {x : ℝ} (h : 1 < |x|) : recip x = x⁻¹ := by
  have p : 0 < |x| := by linarith
  have h' : 1-x^2 ≤ 0 := by nlinarith [sq_abs x]
  rw [recip,smoothTransition.zero_of_nonpos h',add_zero]
  field_simp [abs_pos.mp p]

theorem recip_error (x : ℝ) : |1 - x * recip x| ≤ 1 := by
  rw [recip,← mul_div_assoc,← sq]
  have h := smoothTransition.nonneg (1-x^2)
  have b := div_le_one_of_le₀ (le_add_of_nonneg_right (a := x^2) h) (by positivity)
  exact abs_le.mpr ⟨by linarith,sub_le_self _ (by positivity)⟩


private theorem recip_bound (i : ℕ) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ i recip x‖ ≤ C := by
  obtain ⟨C,h⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (recip_smooth.continuous_iteratedFDeriv (m := i) (by simp)).continuousOn
  refine ⟨max C i.factorial,fun x => ?_⟩
  rcases le_or_gt |x| 1 with hx|hx
  · exact le_max_of_le_left (h x (abs_le.mp hx))
  have a : recip =ᶠ[𝓝 x] Inv.inv :=
    ((continuous_abs.continuousAt.eventually (lt_mem_nhds hx))).mono (fun _ h => recip_eq h)
  apply le_max_of_le_right
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,a.iteratedDeriv_eq i,
    iteratedDeriv_eq_iterate,iter_deriv_inv,Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_zpow]
  simp only [abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast]
  exact mul_le_of_le_one_right (by positivity) (zpow_le_one_of_nonpos₀ hx.le (by omega))


/-- A single constant bounding all the derivatives through a prescribed order. -/
theorem finite_bound {Q : ℕ → ℝ → Prop} (n : ℕ) (h : ∀ i, ∃ C, Q i C)
    (mono : ∀ i C D, C ≤ D → Q i C → Q i D) :
    ∃ C, 1 ≤ C ∧ ∀ i ≤ n, Q i C := by
  choose c hc using h
  obtain ⟨C,hC⟩ := ((Finset.range (n+1)).image c).exists_le
  exact ⟨max 1 C,le_max_left _ _,fun i hi =>
    mono i _ _ (le_max_of_le_right (hC _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr
      (by omega : i < n+1))))) (hc i)⟩

variable {m : ℝ}

theorem V_smooth (hm : 0 < m) : ContDiff ℝ ∞ (V m) := by
  have y : ContDiff ℝ ∞ (fun x : Space => ‖x‖^2) := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact contDiff_id.inner ℝ contDiff_id
  have l : ContDiff ℝ ∞ (fun x : Space => m^2+‖x‖^2) := contDiff_const.add y
  exact ((l.sqrt (fun p => by positivity)).inv (fun p => by positivity)).smul contDiff_id


theorem symbol_smooth (hm : 0 < m) (τ : ℝ) (k : Space) :
    ContDiff ℝ ∞ (symbol m τ k) := contDiff_const.add ((V_smooth hm).inner ℝ contDiff_const)

private theorem symbol_bound (hm : 0 < m) (P : ℝ) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (τ : ℝ) (k p : Space), p ∈ closedBall 0 P →
      ∀ i : ℕ, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i (symbol m τ k) p‖ ≤ ‖k‖*C := by
  obtain ⟨C,pc,bd⟩ := finite_bound
    (Q := fun i C => ∀ p ∈ closedBall (0 : Space) P, ‖iteratedFDeriv ℝ i (V m) p‖ ≤ C)
    n (fun i => (isCompact_closedBall _ _).exists_bound_of_continuousOn
      ((V_smooth hm).continuous_iteratedFDeriv (m := i) (by simp)).continuousOn)
    (fun _ _ _ h b x hx => (b x hx).trans h)
  refine ⟨C,pc,fun τ k p hp i hi hin => ?_⟩
  let L : Space →L[ℝ] ℝ := innerSL ℝ k
  have eq : symbol m τ k = fun x => (L ∘ V m) x + τ := by
    funext x
    simp [symbol, L,real_inner_comm k,add_comm]
  rw [eq,iteratedFDeriv_add_const hi,L.iteratedFDeriv_comp_left
    (V_smooth hm).contDiffAt (by simp)]
  refine (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul ?_ (bd i hin p hp) (norm_nonneg _) (norm_nonneg _))
  exact L.opNorm_le_bound (norm_nonneg _) fun x => by
    simpa [L] using abs_real_inner_le_norm k x

/-- The smooth inverse factor before dividing by η times frequency. -/
def filterSymbol (m τ : ℝ) (k : Space) (η : ℝ) :=
  recip ∘ ((η*(|τ|+‖k‖))⁻¹ • symbol m τ k)

theorem filter_smooth (hm : 0 < m) (τ : ℝ) (k : Space) (η : ℝ) :
    ContDiff ℝ ∞ (filterSymbol m τ k η) :=
  recip_smooth.comp ((symbol_smooth hm τ k).const_smul (η*(|τ|+‖k‖))⁻¹)

theorem filter_bound (hm : 0 < m) (P : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ) (k : Space) (η : ℝ), 0 < |τ| + ‖k‖ → 0 < η → η ≤ 1 →
      ∀ p ∈ closedBall (0 : Space) P, ∀ i ≤ n,
      ‖iteratedFDeriv ℝ i (filterSymbol m τ k η) p‖ ≤ C / η^n := by
  obtain ⟨D,pD,b⟩ := symbol_bound hm P n
  obtain ⟨B,pB,h⟩ := finite_bound
    (Q := fun i C => ∀ x, ‖iteratedFDeriv ℝ i recip x‖ ≤ C)
    n recip_bound (fun _ _ _ h b x => (b x).trans h)
  have d : 0 < D := by linarith
  have z : 0 < B := by linarith
  refine ⟨n.factorial * B * D^n,by positivity,fun τ k η pa pe le p hp i hi => ?_⟩
  have y : 1 ≤ D/η := (one_le_div pe).mpr (le.trans pD)
  refine (norm_iteratedFDeriv_comp_le recip_smooth ((symbol_smooth hm τ k).const_smul
    (η*(|τ|+‖k‖))⁻¹) (n := i) (by simp) p (C := B) (D := D/η)
    (fun j hj => h j (hj.trans hi) _) ?_).trans ?_
  · intro j pj hj
    change ‖iteratedFDeriv ℝ j ((η*(|τ|+‖k‖))⁻¹ • symbol m τ k) p‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply ((symbol_smooth hm τ k).of_le (by simp)).contDiffAt,
      norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    refine le_trans ?_ (le_self_pow₀ y (by omega : j ≠ 0))
    rw [inv_mul_le_iff₀ (by positivity)]
    refine (b τ k p hp j pj (hj.trans hi)).trans ?_
    field_simp
    nlinarith [mul_nonneg (abs_nonneg τ) d.le]
  · rw [mul_div_assoc,← div_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) z.le)
      (pow_le_pow_right₀ y hi) (by positivity) (by positivity)

/-- Test for the distributional streaming equation on a single nonzero frequency. -/
def probe (φ : Space → ℝ) (m τ : ℝ) (k : Space) (η : ℝ) :=
  (η*(|τ|+‖k‖))⁻¹ • (φ * filterSymbol m τ k η)

theorem probe_smooth {φ : Space → ℝ} (c : ContDiff ℝ ∞ φ)
    (hm : 0 < m) (τ : ℝ) (k : Space) (η : ℝ) : ContDiff ℝ ∞ (probe φ m τ k η) :=
  (c.mul (filter_smooth hm τ k η)).const_smul (η*(|τ|+‖k‖))⁻¹

/-- C² cost of testing against the truncated inverse streaming operator. -/
theorem probe_bound {φ : Space → ℝ} (c : ContDiff ℝ ∞ φ) (hm : 0 < m) (P : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ) (k : Space) (η : ℝ), 0 < |τ| + ‖k‖ → 0 < η → η ≤ 1 →
      ∀ p ∈ closedBall (0 : Space) P, ∀ i : ℕ, i ≤ 2 →
      ‖iteratedFDeriv ℝ i (probe φ m τ k η) p‖ ≤ C / (η^3*(|τ|+‖k‖)) := by
  obtain ⟨D,pD,b⟩ := filter_bound hm P 2
  obtain ⟨B,pB,h⟩ := finite_bound
    (Q := fun i C => ∀ p ∈ closedBall (0 : Space) P, ‖iteratedFDeriv ℝ i φ p‖ ≤ C)
    2 (fun i => (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (c.continuous_iteratedFDeriv (m := i) (by simp)).continuousOn)
    (fun _ _ _ h b x hx => (b x hx).trans h)
  have z : 0 < B := by linarith
  refine ⟨4*B*D,by positivity,fun τ k η pa pe le p hp i hi => ?_⟩
  have cf : ContDiff ℝ ∞ (φ * filterSymbol m τ k η) := c.mul (filter_smooth hm τ k η)
  rw [probe,iteratedFDeriv_const_smul_apply (cf.of_le (by simp)).contDiffAt,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have f := norm_iteratedFDeriv_mul_le c (filter_smooth hm τ k η) p (n := i) (by simp)
  have u : ‖iteratedFDeriv ℝ i (φ * filterSymbol m τ k η) p‖ ≤
      ∑ j ∈ Finset.range (i+1), (i.choose j : ℝ) * B * (D / η^2) := by
    refine f.trans (Finset.sum_le_sum fun j hj => ?_)
    have hj' := Finset.mem_range.mp hj
    gcongr
    · exact h j (by omega) p hp
    · exact b τ k η pa pe le p hp _ (by omega)
  simp_rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose] at u
  refine (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (η*(|τ|+‖k‖))⁻¹)).trans ?_
  push_cast
  field_simp
  have a : (2:ℝ)^i ≤ 4 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi).trans (by norm_num)
  linarith [mul_le_mul_of_nonneg_right a pD]

/-- Error left after testing the streaming equation, bounded and confined to resonance. -/
theorem probe_error (φ : Space → ℝ) {P τ η : ℝ} {k : Space}
    (pa : 0 < |τ|+‖k‖) (pe : 0 < η) {p : Space} (hp : p ∈ closedBall (0 : Space) P) :
    |φ p - probe φ m τ k η p * symbol m τ k p| ≤
      (slab m P τ k η).indicator (fun x => |φ x|) p := by
  let x := (η*(|τ|+‖k‖))⁻¹ * symbol m τ k p
  have eq : φ p - probe φ m τ k η p * symbol m τ k p = φ p * (1 - x * recip x) := by
    change φ p - (η*(|τ|+‖k‖))⁻¹ * (φ p * recip x) * symbol m τ k p = _
    unfold x
    ring
  rw [eq,abs_mul]
  by_cases h : p ∈ slab m P τ k η
  · rw [indicator_of_mem h]
    exact mul_le_of_le_one_right (abs_nonneg _) (recip_error x)
  · rw [indicator_of_notMem h]
    have hx : 1 < |x| := by
      unfold x
      rw [abs_mul,abs_of_pos (by positivity),lt_inv_mul_iff₀
        (by positivity),mul_one]
      exact lt_of_not_ge fun b => h ⟨hp,b⟩
    rw [recip_eq hx,mul_inv_cancel₀ (abs_pos.mp (by linarith : 0 < |x|))]
    simp
