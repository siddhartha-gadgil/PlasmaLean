/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedEstimate
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergyTransferPlateau

/-! # Removing the drift and angular errors in the paired inequality -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Absorption

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {W W' : ℝ → Y × Y → ℝ} {η P₀ L₀ α a b : ℝ} {S : Set Y}
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ}

open Translate

variable {rate : Fin 6 → ℝ} {χ : Y → ℝ} {b₀ : ScalePath} {v : ℝ → ℝ}
    {C D₀ J₀ : ℝ}

theorem estimate_limit (test : Test T η P₀ L₀ S W W') (i : Fin 6)
    (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (p : 0 < rate i) (law : ∀ s, 0 < s → angle i s = rate i/s^3)
    (s : η ≤ 1) (g : Energy.Regular r rate (tsupport χ) b₀)
    (k : IsCompact (tsupport χ))
    (h : Energy.SecondWithin r C χ v rate b₀)
    (m : ∀ t ∈ Icc 0 T, Energy.SecondWeight η χ v (W t))
    (o : ∀ t ∈ Icc 0 T, ∀ x ∉ tsupport χ ×ˢ tsupport χ, W t x = 0)
    (st : Tendsto (fun n => launchEntropy l r₀ Z i (b₀.a n*b₀.δ n) (b₀.δ n) η W)
      atTop (𝓝 D₀))
    (dr : Tendsto (fun n => smoothedIntegral r Q i (rate i) (b₀.a n*b₀.δ n)
      (b₀.δ n) η W W') atTop (𝓝 J₀)) :
    -D₀ ≤ J₀ + (197*C + 3*base (rate i) L₀ (fieldBound i e M P D T par) P₀ * total T W) := by
  have ht := r.pt
  have a := (test.band 0 ⟨le_rfl,ht.le⟩).width
  have u := (g.paired_drift i k test.continuous o a).2
  have z := (g.paired_spin i k test.continuous o a).2
  let F := 197*C + 3*base (rate i) L₀ (fieldBound i e M P D T par) P₀ * total T W
  have l := (dr.add u).add ((z.const_mul (error (rate i) L₀ P₀)).const_add F)
  rw [add_zero,mul_zero,add_zero] at l
  apply le_of_tendsto_of_tendsto st.neg l
  filter_upwards [h,b₀.thin.eventually (gt_mem_nhds (half_pos a))] with n hn tn
  obtain ⟨j,_,f⟩ := hn i η ⟨a,s⟩ W test.continuous.measurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun t x => m t (Ioc_subset_Icc_self x))
  have pb := b₀.positive n
  apply (estimate r test i src p law (mul_pos (b₀.window n).1 pb) pb
    (by linarith : 2*b₀.δ n ≤ η) j).trans
  exact add_le_add le_rfl (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left f (by norm_num)) le_rfl) le_rfl)

end Absorption

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
