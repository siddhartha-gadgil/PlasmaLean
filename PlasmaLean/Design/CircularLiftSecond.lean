/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTransportNext

/-! # Higher regularity of the angular Fourier solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

private theorem split_map (D : Angles →L[ℂ] ℂ) :
    D = D (1,0) • ContinuousLinearMap.fst ℂ ℂ ℂ + D (0,1) • ContinuousLinearMap.snd ℂ ℂ ℂ := by
  apply ContinuousLinearMap.ext
  intro x
  change D x = D (1,0) * x.1 + D (0,1) * x.2
  rw [mul_comm, mul_comm _ x.2, ← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

/-- Each directional derivative multiplies the modes by a linear factor.
Iterating on the same interior strip gives all finite orders. -/
theorem Decay.smooth {s A σ : ℝ} {n : ℕ} {a : Mode → ℂ}
    (h : Decay a A s n) (ha : 0 ≤ A) (hs : 0 < σ) (hu : σ ≤ 1)
    {z : Angles} (hz : z ∈ strip (s-σ)) (m : ℕ) :
    ContDiffAt ℂ m (series a) z := by
  induction m generalizing a n with
  | zero =>
    exact contDiffAt_zero.mpr ⟨_, (strip_open _).mem_nhds hz,
      fun w hw => (h.diff ha hs hu hw).continuousAt.continuousWithinAt⟩
  | succ m ih =>
    have dir (v : Angles) (hv : ‖v‖ = 1) :
        ContDiffAt ℂ m (fun w => fderiv ℂ (series a) w v) z := by
      let b (k : Mode) := a k * phaseK k v
      have hb : Decay b A s (n+1) := by
        intro k
        have le := (phaseK k).le_of_opNorm_le (phaseK_bound k) v
        rw [hv,mul_one] at le
        rw [show b k = a k * phaseK k v by rfl,norm_mul,pow_succ]
        refine (mul_le_mul (h k) le (norm_nonneg _) ((norm_nonneg _).trans (h k))).trans_eq ?_
        ring
      apply (ih hb).congr_of_eventuallyEq
      filter_upwards [(strip_open _).eventually_mem hz] with w hw
      rw [h.apply ha hs hu hw, series]
      exact tsum_congr fun k => mul_right_comm _ _ _
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fderiv ℂ (series a), ⟨_, (strip_open _).mem_nhds hz,
      fun w hw => (h.diff ha hs hu hw).differentiableAt.hasFDerivAt⟩, ?_⟩
    have da := (dir (1,0) (by simp [Prod.norm_def])).smul
      (contDiffAt_const (c := ContinuousLinearMap.fst ℂ ℂ ℂ))
    have du := (dir (0,1) (by simp [Prod.norm_def])).smul
      (contDiffAt_const (c := ContinuousLinearMap.snd ℂ ℂ ℂ))
    exact (da.add du).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => split_map _)

theorem StripFunction.smooth {s A : ℝ} {f : Angular} (h : StripFunction s A f)
    {z : Angles} (hz : z ∈ strip s) (m : ℕ) : ContDiffAt ℂ m f z := by
  have ha := (norm_nonneg _).trans (h.bound z hz)
  obtain ⟨r,lo,hi⟩ := exists_between (max_lt hz.1 hz.2)
  let σ := min 1 ((r - max |z.1.im| |z.2.im|)/2)
  have pos : 0 < σ := lt_min one_pos (half_pos (sub_pos.mpr lo))
  have le : σ ≤ 1 := min_le_left _ _
  have sub : max |z.1.im| |z.2.im| < r - σ := by
    have half : σ ≤ (r - max |z.1.im| |z.2.im|)/2 := min_le_right _ _
    linarith
  have mem : z ∈ strip (r-σ) := max_lt_iff.mp sub
  have sr : σ < r := by linarith [(abs_nonneg _).trans (le_max_left |z.1.im| |z.2.im|)]
  apply ((h.decay (pos.trans sr) hi).smooth ha pos le mem m).congr_of_eventuallyEq
  filter_upwards [(strip_open _).eventually_mem mem] with w hw
  exact (h.expand ha hi pos le sr w hw).symm

theorem StripFunction.second {s A : ℝ} {f : Angular} (h : StripFunction s A f)
    {z : Angles} (hz : z ∈ strip s) : ContDiffAt ℂ 2 f z := h.smooth hz 2

/-- The generating function itself may carry a nonzero affine drift in
either angle. Only the remainder must satisfy periodic strip bounds. -/
theorem angular_second {s A : ℝ} {f : Angular} {a b : ℂ}
    (h : StripFunction s A (fun z => f z - (a*z.1+b*z.2)))
    {z : Angles} (hz : z ∈ strip s) : ContDiffAt ℂ 2 f z := by
  have ha : ContDiffAt ℂ 2 (fun w : Angles => a*w.1+b*w.2) z := by fun_prop
  exact ((h.second hz).add ha).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w => (sub_add_cancel _ _).symm)

end PlasmaLean.Circular.CoilControl.Newton
