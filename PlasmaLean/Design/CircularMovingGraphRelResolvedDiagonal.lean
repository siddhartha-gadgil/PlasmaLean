/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSurvival

/-! # Fixed-width continuation from three separated scales -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

/-- If every simultaneous limit succeeds, one can first fix a large
width, then a sufficiently large device, and finally remove particle
regularization on that fixed physical launch. -/
theorem diagonal {P : ℝ → ℝ → ℕ → Prop}
    (f : ∀ (w Λ : ℕ → ℝ) (m : ℕ → ℕ),
      (∀ n, 0 < w n) → (∀ n, 0 < Λ n) →
      Tendsto Λ atTop atTop → Tendsto w atTop atTop →
      Tendsto (fun n => w n / Λ n) atTop (𝓝 0) → Tendsto m atTop atTop →
      ∀ᶠ n in atTop, P (w n) (Λ n) (m n)) :
    ∀ᶠ w in atTop, ∀ᶠ Λ in atTop, ∀ᶠ m in atTop, P w Λ m := by
  by_contra! bad
  have choices (n : ℕ) :
      ∃ (w Λ : ℝ) (m : ℕ), (n:ℝ)+1 ≤ w ∧ w ≤ Λ ∧ w / Λ ≤ 1/(n+1:ℝ) ∧
        n ≤ m ∧ ¬P w Λ m := by
    obtain ⟨w,b,p⟩ := (bad.and_eventually (eventually_ge_atTop ((n:ℝ)+1))).exists
    have l : Tendsto (fun x : ℝ => w / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have e := l.eventually (gt_mem_nhds (show (0:ℝ) < 1/(n+1:ℝ) by positivity))
    obtain ⟨Λ,c,q,h⟩ := (b.and_eventually ((eventually_ge_atTop w).and e)).exists
    obtain ⟨m,g,j⟩ := (c.and_eventually (eventually_ge_atTop n)).exists
    exact ⟨w,Λ,m,p,q,h.le,j,g⟩
  choose w Λ m i j k h a using choices
  have pw (n) : 0 < w n := lt_of_lt_of_le (by positivity) (i n)
  have pl (n) := (pw n).trans_le (j n)
  have b : Tendsto w atTop atTop :=
    tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one).trans (i n))
      tendsto_natCast_atTop_atTop
  have l := tendsto_atTop_mono j b
  have r : Tendsto (fun n => w n / Λ n) atTop (𝓝 0) :=
    squeeze_zero (fun n => (div_pos (pw n) (pl n)).le) k tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,g⟩ := (f w Λ m pw pl l b r (tendsto_atTop_mono h tendsto_id)).exists
  exact a n g

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
