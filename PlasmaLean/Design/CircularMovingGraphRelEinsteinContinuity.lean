/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinLocalBudget

/-! # Passing almost-everywhere heat inequalities to startup -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Brightness

open Bath.Burn.Rel.Einstein Grey

private theorem good_times {D : Set Space} {J : ℝ → Space → ℝ}
    (h : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), ∀ᵐ z ∂volume.restrict D, J t z ≤ 0)
    (n : ℕ) : ∃ t ∈ Ioo (0:ℝ) (min 10 (1/(n+1:ℝ))), ∀ᵐ z ∂volume.restrict D, J t z ≤ 0 := by
  let τ : ℝ := min 10 (1/(n+1:ℝ))
  have y : 0 < volume (Ioo 0 τ) := by
    rw [Real.volume_Ioo,sub_zero,ENNReal.ofReal_pos]
    unfold τ
    positivity
  have l : τ ≤ 10 := min_le_left _ _
  have : NeBot (ae (volume.restrict (Ioo 0 τ))) := by
    apply ae_neBot.mpr
    intro q
    have w := Measure.restrict_apply_univ (μ := volume) (Ioo 0 τ)
    rw [q,FunLike.coe_zero,Pi.zero_apply] at w
    exact y.ne w
  exact ((ae_restrict_mem measurableSet_Ioo).and
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right l) h)).exists

/-- A single sequence of good times suffices, even without a joint
measurability hypothesis on the radiation law. -/
theorem launch_limit {D : Set Space} {J : ℝ → Space → ℝ}
    (h : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), ∀ᵐ z ∂volume.restrict D, J t z ≤ 0) :
    ∀ᵐ z ∂volume.restrict D,
      ContinuousWithinAt (fun s => J s z) (Icc (0:ℝ) 10) 0 → J 0 z ≤ 0 := by
  choose t e w using good_times h
  filter_upwards [ae_all_iff.mpr w] with z u c
  by_contra! b
  have v : ∀ᶠ s in 𝓝[Icc (0:ℝ) 10] 0, 0 < J s z := c.eventually (lt_mem_nhds b)
  obtain ⟨δ,o,a⟩ := Metric.mem_nhdsWithin_iff.mp v
  obtain ⟨n,j⟩ := exists_nat_one_div_lt o
  obtain ⟨i,k⟩ := lt_min_iff.mp (e n).2
  have g : t n ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (e n).1]
    exact k.trans j
  exact (not_lt.mpr (u n)) (a ⟨g,(e n).1.le,i.le⟩)

/-- Necessary launch inequality. The only continuous radiation
observable required here is the stock q itself, from the right. -/
theorem startup_inequality {D : Set Space} {q : ℝ → Space → ℝ}
    {G : Space → ℝ} {i : ℝ} (c : Rel.Control)
    (h : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), ∀ᵐ z ∂volume.restrict D,
      response c t * G z * (i*temperature c t-q t z) ≤ i*(1+c.C t)) :
    ∀ᵐ z ∂volume.restrict D,
      ContinuousWithinAt (fun s => q s z) (Icc (0:ℝ) 10) 0 →
        response c 0 * G z * (i*temperature c 0-q 0 z) ≤ i*(1+c.C 0) := by
  let J := fun t z => response c t * G z * (i*temperature c t-q t z) - i*(1+c.C t)
  have m : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), ∀ᵐ z ∂volume.restrict D, J t z ≤ 0 :=
    h.mono fun _ a => a.mono fun _ b => sub_nonpos.mpr b
  filter_upwards [launch_limit m] with z hz v
  have g : (0:ℝ) ∈ Icc 0 10 := by norm_num
  have j := (temperature_rate c g).continuousAt.continuousWithinAt (s:=Icc (0:ℝ) 10)
  apply sub_nonpos.mp
  apply hz
  exact (((response_continuous c 0 g).mul continuousWithinAt_const |>.mul
    ((continuousWithinAt_const.mul j).sub v))).sub
      (continuousWithinAt_const.mul (continuousWithinAt_const.add (c.continuous_C 0 g)))


end Brightness
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
