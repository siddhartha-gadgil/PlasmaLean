/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayOperator

/-! # Writing both half integrals on a fixed compact cylinder -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


def times := Icc ((1:ℝ)/2) 1

theorem time_pos {t : ℝ} (h : t ∈ times) : 0 < t := (by norm_num : (0:ℝ) < 1/2).trans_le h.1

theorem time_inverse {t : ℝ} (h : t ∈ times) : t⁻¹ ≤ 2 :=
  (inv_le_iff_one_le_mul₀ (time_pos h)).mpr (by linarith [h.1])

theorem time_compact : IsCompact times := isCompact_Icc

def piece (G : Space → Space → Space) (z : Space) (p : Space × ℝ) :=
  p.2⁻¹ ^ 3 • G (base p.2 z p.1) p.1

def average (K : Set Space) (G : Space → Space → Space) (z : Space) :=
  ∫ p in K ×ˢ times, piece G z p

variable {G : Space → Space → Space} {K L : Set Space}

theorem Localized.piece_smooth (h : Localized G) (z : Space) (p : Space × ℝ)
    (t : 0 < p.2) : ContDiffAt ℝ ∞ (Function.uncurry (piece G)) (z,p) := by
  have i : ContDiffAt ℝ ∞ (fun q : Space × Space × ℝ => q.2.2⁻¹) (z,p) :=
    contDiffAt_snd.snd.inv t.ne'
  have b : ContDiffAt ℝ ∞ (fun q : Space × Space × ℝ => base q.2.2 q.1 q.2.1) (z,p) :=
    i.smul (contDiffAt_fst.sub ((contDiffAt_const.sub contDiffAt_snd.snd).smul contDiffAt_snd.fst))
  exact (i.pow 3).smul (h.smooth.contDiffAt.comp _ (b.prodMk contDiffAt_snd.fst))

theorem Localized.piece_integrable (h : Localized G) (c : IsCompact K) (z : Space) :
    IntegrableOn (piece G z) (K ×ˢ times) :=
  ContinuousOn.integrableOn_compact (c.prod time_compact) fun p hp =>
    ((h.piece_smooth z p (time_pos hp.2)).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

theorem average_eq (h : Localized G) (c : IsCompact K)
    (off : ∀ b y, y ∉ K → G b y = 0) (z : Space) :
    average K G z = ∫ t in (1:ℝ)/2..1, slice G t z := by
  have i : Integrable (piece G z) ((volume.restrict K).prod (volume.restrict times)) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact h.piece_integrable c z
  have e (t : ℝ) : slice G t z = ∫ y in K, piece G z (y,t) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => by simp [off _ _ hy])).symm
  unfold average
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod_symm _ i,
    intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc]
  simp_rw [e]
  rfl

/-- Use the endpoint with larger weight as the dependent variable.
The two integrals now use just the interval [1/2,1]. -/
theorem two_averages (h : Localized G) (c : IsCompact K) (d : IsCompact L)
    (l : ∀ b y, y ∉ K → G b y = 0) (k : ∀ b y, b ∉ L → G b y = 0) :
    sweep G = fun z => average K G z + average L (Function.swap G) z := by
  funext z
  let F := fun t => mix G (t,z)
  have p : Continuous F := h.mix_smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have first : average K G z = ∫ t in (0:ℝ)..1/2, F t := by
    rw [average_eq h c l]
    have e := intervalIntegral.integral_comp_sub_left (a := (1:ℝ)/2) (b := 1) F 1
    rw [sub_self,show (1:ℝ)-1/2 = 1/2 by norm_num] at e
    rw [← e]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num)]
    intro t ht
    have r := start G (show 1-t < 1 by linarith [ht.1]) z
    rw [sub_sub_cancel] at r
    exact r.symm
  have last : average L (Function.swap G) z = ∫ t in (1:ℝ)/2..1, F t := by
    rw [average_eq h.flip d (fun b y => k y b)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num)]
    exact fun _ ht => (finish G (time_pos ht) z).symm
  rw [first,last,intervalIntegral.integral_add_adjacent_intervals (p.intervalIntegrable _ _)
    (p.intervalIntegrable _ _),sweep,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
