/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossConeRates

/-! # Sharp survival inequalities for every regular interior cut -/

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

namespace Gross.Cone
open scoped Interval

variable {D W : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g k : Space → ℝ} {f : ℝ × Space → ℝ}


/-- The cut eroded at light speed, read backwards from b. A causal
curve launched inside this cone cannot exit the cut through b. -/
theorem safe_path {X : ℝ → Space}
    (ht : t ∈ I) (x : X s ∈ safe D b s) (v : causal s X) (st : s ≤ t) (tb : t ≤ b) :
    X t ∈ safe D b t ∧ X t ∈ D := by
  have e : X t ∈ safe D b t :=
    (show 0 < margin D b (s,X s) from x).trans_le (margin_grows D b (s,X s) (t,X t) (v t ht st))
  exact ⟨e,safe_sub D tb e⟩

theorem safe_launch (d : Regular D) (hs : s ∈ I) (hb : b ∈ I) :
    D \ risk D ⊆ safe D b s := by
  rintro x ⟨hx,h⟩
  have ne : D ≠ univ := fun e => d.bd.isCompact_closure.ne_univ (by rw [e,closure_univ])
  obtain ⟨z,hz,v⟩ := exists_mem_frontier_infDist_compl_eq_dist hx ne
  change 0 < infDist x Dᶜ - SI.light*(b-s)
  rw [v,sub_pos]
  by_contra! k
  have l := k.trans (mul_le_mul_of_nonneg_left ((sub_le_self b hs.1).trans hb.2) light_pos.le)
  exact h ⟨hx,mem_cthickening_of_dist_le _ _ _ _ hz l⟩

/-- Lower bound for the actual Eulerian balance, without a path law.
It adds the signed source only on the causal interior at each time.
A local sink may destroy inventory there, a birth there contributes,
and a crossing elsewhere cannot cancel either entry. -/
def Survives (D : Set Space) (ρ S : ℝ → Space → ℝ) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, a ≤ b →
    IntervalIntegrable (rate D b S) volume a b ∧
    Cuts.mass (safe D b a) ρ a + (∫ t in a..b, rate D b S t) ≤ Cuts.mass D ρ b

theorem Channel.survives (h : Channel W M ρ S J) (d : Regular D) (sub : D ⊆ W) :
    Survives D ρ S := by
  intro a ha b hb hab
  obtain ⟨w,v⟩ := exhaust D a b
  have e (t : ℝ) (ht : t ∈ Icc a b) :
      Tendsto (fun n => tested (w n) ρ t) atTop (𝓝 (Cuts.mass (safe D b t) ρ t)) := by
    have z := h.density t (Icc_subset_Icc ha.1 hb.2 ht)
    exact v.limit d ht z.1 (ae_restrict_of_ae_restrict_of_subset sub z.2)
  have u := e b (right_mem_Icc.mpr hab)
  rw [safe_end d] at u
  refine ⟨rate_int d sub h.toBalance ha hb hab,?_⟩
  exact le_of_tendsto_of_tendsto ((e _ (left_mem_Icc.mpr hab)).add
    (v.rate_limit d sub h.toBalance ha hb hab)) u
    (.of_forall fun n => survive d sub h (v.test n) ha hb hab)

end Gross.Cone

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
