/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Finite-time confinement from a fourth-order energy defect -/

@[expose] public section
namespace PlasmaLean.Circular
open Filter Real Asymptotics
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] {R : E → E} {I : E → ℝ} {c C : ℝ}

private theorem energy_bounds {a b i j : ℝ} (hc : 0 < c) (hC : 0 < C)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : c*a^2 ≤ i ∧ i ≤ C*a^2) (hj : c*b^2 ≤ j ∧ j ≤ C*b^2)
    (he : |j-i| ≤ c/2*a^2) :
    √(c/2/C)*a ≤ b ∧ b ≤ √((C+c/2)/c)*a := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  constructor
  · apply le_of_sq_le_sq _ hb
    rw [mul_pow,sq_sqrt (by positivity),div_mul_eq_mul_div]
    apply (div_le_iff₀ hC).mpr
    nlinarith [hi.1,hj.2]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity),div_mul_eq_mul_div]
    apply (le_div_iff₀ hc).mpr
    nlinarith [hi.2,hj.1]

/-- A fixed pair of radial bounds works for every fixed time prefactor
and every positive relative energy tolerance. The launch neighborhood
is allowed to depend on both. -/
theorem slow_drift_bounds (r0 : R 0 = 0) (cr : ContinuousAt R 0) (i0 : I 0 = 0)
    (hc : 0 < c) (hC : 0 < C)
    (quad : ∀ᶠ z in 𝓝 0, c*‖z‖^2 ≤ I z ∧ I z ≤ C*‖z‖^2)
    (drift : (fun z => I (R z)-I z) =o[𝓝 0] (fun z => ‖z‖^4)) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ K ε : ℝ, 0 < K → 0 < ε →
      ∀ᶠ z in 𝓝 (0:E), ∀ n : ℕ, (n:ℝ)*‖z‖^2 ≤ K →
        l*‖z‖ ≤ ‖R^[n] z‖ ∧ ‖R^[n] z‖ ≤ L*‖z‖ ∧
          |I (R^[n] z)-I z| ≤ ε*‖z‖^2 := by
  let l := √(c/2/C)
  let L := √((C+c/2)/c)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨l,L,by unfold l; positivity,hL,?_⟩
  intro K ε hk hε
  let d := min ε (c/2) / K
  have hd : 0 < d := by unfold d; positivity
  have small := isLittleO_iff.mp drift (show 0 < d/L^4 by positivity)
  have tr : Tendsto R (𝓝 0) (𝓝 0) := by simpa only [r0] using cr.tendsto
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp (small.and (tr.eventually quad))
  have ev : ∀ᶠ z in 𝓝 (0:E), L*‖z‖ < δ := by
    refine Metric.eventually_nhds_iff.mpr ⟨δ/L,by positivity,?_⟩
    intro z hz
    rw [dist_zero_right] at hz
    rw [mul_comm]
    exact (lt_div_iff₀ hL).mp hz
  filter_upwards [ev,quad] with z hz hi n hn
  by_cases he : z = 0
  · subst z
    simp [Function.iterate_fixed r0,i0]
  have sum_le (m : ℕ) (hm : (m:ℝ)*‖z‖^2 ≤ K) :
      m*(d*‖z‖^4) ≤ min ε (c/2)*‖z‖^2 := by
    calc
      _ = ((m:ℝ)*‖z‖^2)*d*‖z‖^2 := by ring
      _ ≤ K*d*‖z‖^2 := by gcongr
      _ = _ := by rw [show K*d = min ε (c/2) by unfold d; field_simp]
  have step (m : ℕ) (hm : (m:ℝ)*‖z‖^2 ≤ K) :
      (c*‖R^[m] z‖^2 ≤ I (R^[m] z) ∧ I (R^[m] z) ≤ C*‖R^[m] z‖^2) ∧
      |I (R^[m] z)-I z| ≤ m*(d*‖z‖^4) := by
    induction m with
    | zero => simpa using hi
    | succ m ih =>
      have prev : (m:ℝ)*‖z‖^2 ≤ K := by
        push_cast at hm
        nlinarith [sq_nonneg ‖z‖]
      obtain ⟨hj,hs⟩ := ih prev
      have hbound := energy_bounds hc hC (norm_nonneg _) (norm_nonneg _) hi hj
        (hs.trans ((sum_le m prev).trans (mul_le_mul_of_nonneg_right
          (min_le_right _ _) (sq_nonneg _))))
      have hnear : dist (R^[m] z) 0 < δ := by
        rw [dist_zero_right]
        exact hbound.2.trans_lt hz
      obtain ⟨hdiff,hj'⟩ := hb hnear
      rw [Function.iterate_succ_apply']
      refine ⟨hj',?_⟩
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖R^[m] z‖^4)] at hdiff
      have hstep : |I (R (R^[m] z))-I (R^[m] z)| ≤ d*‖z‖^4 := by
        refine hdiff.trans ?_
        calc
          _ ≤ d/L^4 * (L*‖z‖)^4 := by gcongr; exact hbound.2
          _ = _ := by rw [mul_pow]; field_simp
      refine (abs_sub_le _ (I (R^[m] z)) _).trans ?_
      push_cast
      linarith
  obtain ⟨hj,hs⟩ := step n hn
  have hl := hs.trans (sum_le n hn)
  have hbound := energy_bounds hc hC (norm_nonneg _) (norm_nonneg _) hi hj
    (hl.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)))
  exact ⟨hbound.1,hbound.2,hl.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))⟩

/-- Confinement for any fixed multiple of the inverse squared launch radius. -/
theorem slow_drift (r0 : R 0 = 0) (cr : ContinuousAt R 0) (i0 : I 0 = 0)
    (hc : 0 < c) (hC : 0 < C)
    (quad : ∀ᶠ z in 𝓝 0, c*‖z‖^2 ≤ I z ∧ I z ≤ C*‖z‖^2)
    (drift : (fun z => I (R z)-I z) =o[𝓝 0] (fun z => ‖z‖^4)) :
    ∃ L : ℝ, 0 < L ∧ ∀ K : ℝ, 0 < K →
      ∀ᶠ z in 𝓝 (0:E), ∀ n : ℕ, (n:ℝ)*‖z‖^2 ≤ K → ‖R^[n] z‖ ≤ L*‖z‖ := by
  obtain ⟨_,L,_,hL,h⟩ := slow_drift_bounds r0 cr i0 hc hC quad drift
  refine ⟨L,hL,fun K hK => ?_⟩
  filter_upwards [h K 1 hK one_pos] with z hz n hn
  exact (hz n hn).2.1

end PlasmaLean.Circular
