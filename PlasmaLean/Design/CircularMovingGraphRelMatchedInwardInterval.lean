/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedInwardRate

/-! # Layer length and integrated surface mass without a projection derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank InnerProductSpace
open scoped Classical
namespace Mollifier.Inward
variable {O W : Set Space} {b : Surface O} {d : Space → ℝ}
variable {r h K M q t s : ℝ} {a x y z v : Space}
open Ray (times time_pos)
variable {D : Space → ℝ}


theorem layer_value (g : Geometry b d W h K) (p : 0 < r)
    (m : x ∈ cthickening r (frontier O)) : |d x| ≤ K*r := by
  rw [cthickening_eq_biUnion_closedBall _ p.le,isClosed_frontier.closure_eq,g.level.front] at m
  obtain ⟨y,i⟩ := mem_iUnion.mp m
  obtain ⟨⟨u,rfl⟩,n⟩ := mem_iUnion.mp i
  have w := g.depth x (b.F u)
  rw [g.level.vanishing,sub_zero,Real.norm_eq_abs] at w
  exact w.trans (mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) g.constant.le)

variable (g : Geometry b d W h K) (ma : a ∈ frontier O) (mv : v ∈ pad d h a)
  (i : q ∈ times) (my : Ray.base q z v ∈ ball a (h/8)) (j : s ∈ Icc q 1)
include g ma mv i my j

theorem duration (p : 0 < r)
    (l : Ray.base q z v ∈ cthickening r (frontier O))
    (u : Ray.base s z v ∈ cthickening r (frontier O)) :
    s-q ≤ 8*K*r/h := by
  have c : ContDiff ℝ 1 d := g.level.smooth.of_le (by norm_num)
  have j₁ := (rate_continuous c q z v).mono (Icc_subset_Icc i.1 j.2)
  have m := setIntegral_mono_on (μ:=volume)
    (integrableOn_const (C:=h/4) (measure_Icc_lt_top (a:=q) (b:=s)).ne)
    j₁.integrableOn_Icc measurableSet_Icc
    (fun t e => level_rate g ma mv i my ⟨e.1,e.2.trans j.2⟩)
  rw [path_change c i j,setIntegral_const,Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr j.1),smul_eq_mul] at m
  rw [le_div_iff₀ g.pos]
  linarith only [m,(abs_le.mp (layer_value g p l)).1,(abs_le.mp (layer_value g p u)).2]

theorem gains (p : r ∈ Ioc (0:ℝ) (h/4)) :
    h/4 * (∫ t in Icc q s, mass r (areaMeasure b) (Ray.base t z v)) ≤
      fraction r O (Ray.base s z v) - fraction r O (Ray.base q z v) := by
  have c : ContDiff ℝ 1 (fraction r O) := (smooth_fraction b.regular.bd p.1).of_le (by simp)
  have j₁ := (rate_continuous c q z v).mono (Icc_subset_Icc i.1 j.2)
  have j₂ := ((smooth_mass (μ:=areaMeasure b) p.1).continuous.comp_continuousOn
    (base_continuous z v)).mono (Icc_subset_Icc i.1 j.2)
  rw [← path_change c i j,← integral_const_mul]
  exact setIntegral_mono_on (j₂.integrableOn_Icc.const_mul _) j₁.integrableOn_Icc measurableSet_Icc
    fun t e => fraction_rate g ma mv i my ⟨e.1,e.2.trans j.2⟩ p

theorem below (p : r ∈ Ioc (0:ℝ) (h/4)) :
    fraction r O (Ray.base s z v) ≤ fraction r O z := by
  have c : ContDiff ℝ 1 (fraction r O) := (smooth_fraction b.regular.bd p.1).of_le (by simp)
  have m : 0 ≤ ∫ t in Icc s 1, rate (fraction r O) q z v t := by
    apply setIntegral_nonneg measurableSet_Icc
    intro t ht
    exact (mul_nonneg (show 0 ≤ h/4 by linarith [g.pos])
      (Residual.mass_nonneg p.1 _ _)).trans (fraction_rate g ma mv i my ⟨j.1.trans ht.1,ht.2⟩ p)
  have t := path_change c i (s:=1) ⟨i.2,le_rfl⟩ z v
  have u := path_change c i j z v
  have v₀ := rate_continuous c q z v
  have e := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (v₀.mono (show uIcc q s ⊆ times by rw [uIcc_of_le j.1]; exact Icc_subset_Icc i.1 j.2)
      ).intervalIntegrable
    (v₀.mono (show uIcc s 1 ⊆ times by rw [uIcc_of_le j.2]; exact Icc_subset_Icc (later i j).1 le_rfl)
      ).intervalIntegrable
  rw [intervalIntegral.integral_of_le j.1,intervalIntegral.integral_of_le j.2,
    intervalIntegral.integral_of_le i.2,← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc,u,t,Ray.base_one] at e
  linarith only [m,e]

end Mollifier.Inward

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
