/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CausalCoreBurn
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Tactic

/-!
# Cumulative particle-number crossing for a speed-limited species

The radial primitive is the particle count inside a tube. Its two partial
derivatives encode the number balance and the density on a level set.
Shrinking strips bound the signed time integral of the number flux at the cut.
-/

public section
namespace PlasmaLean.Design.FiniteFuelLeakage

open MeasureTheory Set

/-- Spatially integrated continuity law for a species. The two slots of
`N` are time and radius. The last term `S` is the cumulative reaction sink. -/
def RadialBalance (N : ℝ × ℝ → ℝ) (j σ S : ℝ → ℝ → ℝ) (t r : ℝ) : Prop :=
  HasFDerivAt N ((-j t r - S t r) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    σ t r • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, r)

/-- Reynolds derivative along an actual moving radial level. -/
theorem moving_cut_derivative {N : ℝ × ℝ → ℝ} {j σ S : ℝ → ℝ → ℝ} {t : ℝ}
    {r : ℝ → ℝ} {speed : ℝ} (balance : RadialBalance N j σ S t (r t))
    (hr : HasDerivAt r speed t) :
    HasDerivAt (fun u => N (u, r u)) (-j t (r t) - S t (r t) + σ t (r t) * speed) t := by
  unfold RadialBalance at balance
  have pair : HasDerivAt (fun u : ℝ => (u, r u)) (1, speed) t := (hasDerivAt_id t).prodMk hr
  simpa [Function.comp_def, smul_eq_mul] using
    balance.comp_hasDerivAt t pair

private theorem strip_budget {T : ℝ} (hT : 0 ≤ T) {M f : ℝ → ℝ}
    (hc : ContinuousOn M (Icc 0 T)) (hend : M T = 0) (hint : IntegrableOn f (Icc 0 T))
    (der : ∀ t ∈ Ioo 0 T, ∃ m, HasDerivAt M m t ∧ m ≤ f t) :
    -M 0 ≤ ∫ t in 0..T, f t := by
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g' := deriv M) hT hc
    (fun t ht => ((der t ht).choose_spec.1.differentiableAt.hasDerivAt).hasDerivWithinAt)
    hint (fun t ht => by rw [(der t ht).choose_spec.1.deriv]; exact (der t ht).choose_spec.2)
  simpa [hend] using h

/-- The signed cumulative flux is between minus the initial outer-collar stock
and the initial inner-collar stock. The elapsed time is any chosen prefix.
Only the region swept by the two cuts is tested. -/
theorem moving_cut_flux_bounds (N : ℝ × ℝ → ℝ) (j σ S : ℝ → ℝ → ℝ) {c r T : ℝ}
    (hc : 0 ≤ c) (hT : 0 ≤ T) (continuousN : Continuous N)
    (hj : IntegrableOn (fun t => j t r) (Icc 0 T))
    (pde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Icc (r - c * T) (r + c * T), RadialBalance N j σ S t x)
    (speed : ∀ t ∈ Ioo 0 T, ∀ x ∈ Icc (r - c * T) (r + c * T), |j t x| ≤ c * σ t x)
    (sink : ∀ t ∈ Ioo 0 T, MonotoneOn (S t) (Icc (r - c * T) (r + c * T))) :
    -(N (0, r + c * T) - N (0, r)) ≤ (∫ t in 0..T, j t r) ∧
      (∫ t in 0..T, j t r) ≤ N (0, r) - N (0, r - c * T) := by
  let lo (t : ℝ) := r - c * (T - t)
  let hi (t : ℝ) := r + c * (T - t)
  have center : r ∈ Icc (r - c * T) (r + c * T) := by
    constructor <;> linarith [mul_nonneg hc hT]
  have bounds (t : ℝ) (ht : t ∈ Ioo 0 T) :
      (lo t ∈ Icc (r - c * T) (r + c * T) ∧ lo t ≤ r) ∧
      (hi t ∈ Icc (r - c * T) (r + c * T) ∧ r ≤ hi t) := by
    dsimp [lo, hi, mem_Icc]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩ <;>
      nlinarith only [mul_nonneg hc ht.1.le, mul_nonneg hc (sub_nonneg.mpr ht.2.le),
        mul_nonneg hc hT]
  have df (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt (fun u => N (u, r)) (-j t r - S t r) t := by
    simpa using moving_cut_derivative (r := fun _ => r) (pde t ht r center) (hasDerivAt_const t r)
  have dl (t : ℝ) : HasDerivAt lo c t := by
    simpa [lo] using (((hasDerivAt_id t).const_sub T).const_mul c).const_sub r
  have du (t : ℝ) : HasDerivAt hi (-c) t := by
    simpa [hi] using (((hasDerivAt_id t).const_sub T).const_mul c).const_add r
  constructor
  · apply le_trans _ (strip_budget hT (M := fun t => N (t, hi t) - N (t, r))
      (by dsimp [hi]; fun_prop) (by simp [hi]) hj ?_)
    · simp [hi]
    · intro t ht
      obtain ⟨_, hu, hru⟩ := bounds t ht
      have h := (moving_cut_derivative (pde t ht (hi t) hu) (du t)).sub (df t ht)
      refine ⟨_, h, ?_⟩
      nlinarith only [(abs_le.mp (speed t ht (hi t) hu)).1, sink t ht center hu hru]
  · have h := strip_budget hT (M := fun t => N (t, r) - N (t, lo t))
      (by dsimp [lo]; fun_prop) (by simp [lo]) hj.neg (fun t ht => by
        obtain ⟨⟨hl, hlr⟩, _⟩ := bounds t ht
        have h := (df t ht).sub (moving_cut_derivative (pde t ht (lo t) hl) (dl t))
        refine ⟨_, h, ?_⟩
        change _ ≤ -j t r
        nlinarith only [(abs_le.mp (speed t ht (lo t) hl)).2, sink t ht hl center hlr])
    simpa [lo, intervalIntegral.integral_neg] using neg_le_neg h

/-- The initial stock in a round toroidal collar, normalized by n₀V₁, for
any radial occupancy bounded by one. -/
theorem round_collar_stock (w : ℝ → ℝ) {a h : ℝ} (hh : 0 ≤ h) (ha : h ≤ a)
    (hw : Continuous w) (cap : ∀ u ∈ Icc 0 h, w u ≤ 1) :
    (∫ u in 0..h, 2 * (a - u) * w u) ≤ 2 * a * h - h ^ 2 := by
  have hi := intervalIntegral.integral_mono_on (μ := volume) hh
    ((show Continuous (fun u => 2 * (a - u) * w u) by fun_prop).intervalIntegrable 0 h)
    ((show Continuous (fun u => 2 * (a - u)) by fun_prop).intervalIntegrable 0 h)
    (fun u hu => mul_le_of_le_one_right (by linarith [hu.2]) (cap u hu))
  have he : (∫ u in 0..h, 2 * (a - u)) = 2 * a * h - h ^ 2 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (f := fun _ : ℝ => a)
      (g := fun u : ℝ => u) intervalIntegrable_const (continuous_id.intervalIntegrable 0 h),
      intervalIntegral.integral_const, integral_id]
    simp
    ring
  exact hi.trans_eq he

/-- The actual Lagrange remainder for a smooth inward taper whose launch jet
vanishes at its support boundary. Here u is dimensionless inward distance. -/
theorem flat_taper_pointwise (w : ℝ → ℝ) (k : ℕ) {h M : ℝ}
    (hw : ContDiff ℝ ⊤ w) (flat : ∀ i ≤ k, iteratedDeriv i w 0 = 0)
    (hM : ∀ y ∈ Icc 0 h, |iteratedDeriv (k + 1) w y| ≤ M) {u : ℝ} (hu : u ∈ Icc 0 h) :
    w u ≤ M * u ^ (k + 1) / (k + 1).factorial := by
  rcases eq_or_lt_of_le hu.1 with hz | hpos
  · subst u
    have hw0 : w 0 = 0 := by simpa using flat 0 (Nat.zero_le _)
    simp [hw0]
  have hz : taylorWithinEval w k (uIcc 0 u) 0 u = 0 := by
    rw [taylor_within_apply]
    apply Finset.sum_eq_zero
    intro i hi
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hpos.ne)
      (hw.contDiffAt.of_le le_top) left_mem_uIcc, flat i (Finset.mem_range_succ_iff.mp hi),
      smul_zero]
  obtain ⟨y, hy, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := k) hpos.ne
    (hw.of_le le_top).contDiffOn
  change min 0 u < y ∧ y < max 0 u at hy
  rw [min_eq_left hu.1, max_eq_right hu.1] at hy
  rw [hz, sub_zero, sub_zero] at he
  rw [he]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (hM y ⟨hy.1.le, hy.2.le.trans hu.2⟩)) (pow_nonneg hu.1 _))
    (Nat.cast_nonneg _)

/-- Integrating a kth-order Taylor envelope against the actual radial bore
measure gains one more power of the collar thickness. -/
theorem flat_collar_stock (w : ℝ → ℝ) (k : ℕ) {a h M : ℝ}
    (hh : 0 ≤ h) (ha : h ≤ a) (hM : 0 ≤ M) (hw : Continuous w)
    (bound : ∀ u ∈ Icc 0 h, w u ≤ M * u ^ k / k.factorial) :
    (∫ u in 0..h, 2 * (a - u) * w u) ≤ 2 * a * M * h ^ (k + 1) / (k + 1).factorial := by
  have hi := intervalIntegral.integral_mono_on (μ := volume) hh
    ((show Continuous (fun u => 2 * (a - u) * w u) by fun_prop).intervalIntegrable 0 h)
    ((show Continuous (fun u : ℝ => (2 * a * M / k.factorial) * u ^ k) by
      fun_prop).intervalIntegrable 0 h)
    (fun u hu => by
      have hu0 : 0 ≤ u := hu.1
      have hz : 0 ≤ M * u ^ k / k.factorial := by positivity
      calc
        _ ≤ (2 * (a - u)) * (M * u ^ k / k.factorial) :=
          mul_le_mul_of_nonneg_left (bound u hu) (by linarith [hu.2])
        _ ≤ (2 * a) * (M * u ^ k / k.factorial) :=
          mul_le_mul_of_nonneg_right (by linarith) hz
        _ = _ := by ring)
  rw [intervalIntegral.integral_const_mul, integral_pow] at hi
  simpa [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, div_eq_mul_inv, mul_assoc, mul_comm,
    mul_left_comm] using hi

/-- Normalize by the actual tritium load, including its transition region.
Strict positivity is supplied by the nonempty exterior-stock theorem. -/
theorem positive_fraction_bound {a h F load : ℝ} (hF : 0 < F) (hload : 0.49 ≤ load)
    (hstock : F ≤ 2 * a * h - h ^ 2) :
    0 < F / load ∧ F / load ≤ (2 * a * h - h ^ 2) / 0.49 := by
  exact ⟨div_pos hF (by linarith), (div_le_div_of_nonneg_left hF.le (by norm_num) hload).trans
    (div_le_div_of_nonneg_right hstock (by norm_num))⟩

/-- A dimensionless geometry tolerance suffices for an arbitrary prescribed
positive fraction on every chosen burn prefix. -/
theorem target_fraction {a h F load η : ℝ} (hh : 0 ≤ h) (ha : a ≤ 0.75) (hη : 0 < η)
    (hload : 0.49 ≤ load) (hstock : F ≤ 2 * a * h - h ^ 2)
    (hsize : 1.5 * h < 0.49 * η) : F / load < η := by
  apply (div_lt_iff₀ (by linarith : 0 < load)).mpr
  nlinarith only [hstock, hsize, sq_nonneg h, mul_le_mul_of_nonneg_right ha hh,
    mul_le_mul_of_nonneg_right hload hη.le]

/-- A 6.2-s prefix at the stated sufficient physical minor scale has strictly
less than one percent net leakage relative to the complete tritium load. -/
theorem one_percent {T ℓ a h F load : ℝ} (hT : 0 ≤ T) (hgate : T ≤ 6.2)
    (hscale : 570000000000 ≤ ℓ) (flight : ℓ * h = 299792458 * T) (ha : a ≤ 0.75)
    (stock : F ≤ 2 * a * h - h ^ 2) (hload : 0.49 ≤ load) : F / load < 0.01 := by
  have hℓ : 0 < ℓ := by linarith
  have hhn : 0 ≤ h := nonneg_of_mul_nonneg_right (flight ▸ by positivity) hℓ
  apply (div_lt_iff₀ (by linarith : 0 < load)).mpr
  nlinarith only [hload, stock, sq_nonneg h, mul_le_mul_of_nonneg_right ha hhn,
    mul_le_mul_of_nonneg_right hscale hhn, flight, hgate]

end PlasmaLean.Design.FiniteFuelLeakage
