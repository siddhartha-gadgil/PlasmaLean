/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformMarginal

/-! # Smooth time ramp and expanding momentum annuli -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet Discrepancy.Comparison Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Real

def delay (n : ℕ) (t : ℝ) : ℝ := smoothTransition ((n+1)*t)
def band (n : ℕ) (L : ℝ) (p : Space) : ℝ :=
  smoothTransition ((n+1)*‖p‖^2-1) * delay n (L^2-‖p‖^2)

theorem delay_smooth (n : ℕ) : ContDiff ℝ 1 (delay n) :=
  smoothTransition.contDiff.comp (by fun_prop :
    ContDiff ℝ 1 (fun t : ℝ => (n+1)*t))

theorem band_smooth (n : ℕ) (L : ℝ) : ContDiff ℝ 1 (band n L) := by
  have h : ContDiff ℝ 1 (fun p : Space => ‖p‖^2) := contDiff_id.norm_sq ℝ
  exact (smoothTransition.contDiff.comp
    (((contDiff_const.mul h).sub contDiff_const))).mul
      ((delay_smooth n).comp (contDiff_const.sub h))

theorem band_bound (n : ℕ) (L : ℝ) (p : Space) : band n L p ∈ Icc 0 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    (mul_le_of_le_one_right (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
      (smoothTransition.le_one _)⟩

theorem band_range (n : ℕ) {L : ℝ} (h : 0 ≤ L) :
    tsupport (band n L) ⊆ {p | 1/(n+1:ℝ) ≤ ‖p‖ ∧ ‖p‖ ≤ L} := by
  refine closure_minimal ?_ ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const))
  intro p hp
  change band n L p ≠ 0 at hp
  constructor
  · by_contra! e
    have k := (lt_div_iff₀' (by positivity : (0:ℝ)<n+1)).mp e
    have b : ‖p‖ ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg n (α:=ℝ)) (norm_nonneg p)]
    have m : (n+1:ℝ)*‖p‖^2 - 1 ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left k.le (norm_nonneg p)]
    exact hp (by rw [band,smoothTransition.zero_of_nonpos m,zero_mul])
  · by_contra! e
    have m : (n+1:ℝ)*(L^2-‖p‖^2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (by nlinarith)
    exact hp (by rw [band,delay,smoothTransition.zero_of_nonpos m,mul_zero])

theorem band_compact (n : ℕ) {L : ℝ} (h : 0 ≤ L) : HasCompactSupport (band n L) :=
  (isCompact_closedBall (0:Space) L).of_isClosed_subset (isClosed_tsupport _) fun _ a =>
    mem_closedBall_zero_iff.mpr (band_range n h a).2

theorem delay_one {t : ℝ} (ht : 0 < t) : ∀ᶠ n in atTop, delay n t = 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/t))] with n hn
  exact smoothTransition.one_of_one_le ((div_le_iff₀ ht).mp (hn.trans (le_add_of_nonneg_right zero_le_one)))

theorem band_one {L : ℝ} {p : Space} (u : 0 < ‖p‖) (l : ‖p‖ < L) :
    ∀ᶠ n in atTop, band n L p = 1 := by
  filter_upwards [delay_one (show 0 < L^2-‖p‖^2 by nlinarith),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/‖p‖^2))] with n h hn
  have j := (div_le_iff₀ (by positivity : 0 < ‖p‖^2)).mp (hn.trans (le_add_of_nonneg_right zero_le_one))
  rw [band,h,smoothTransition.one_of_one_le (by linarith),one_mul]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
