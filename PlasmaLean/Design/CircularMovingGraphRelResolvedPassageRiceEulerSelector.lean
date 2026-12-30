/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerSign

/-! # Convergence of the signed normal velocity read by kinetic tests -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Chart

private theorem select_limit {s : ℝ} {a g e : ℕ → ℝ}
    (b : ∀ n, |a n - g n| ≤ 2*e n)
    (l : ∀ n, s ≤ -e n → g n = 0) (r : ∀ n, e n ≤ s → g n = 1)
    (t : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => s * a n) atTop (𝓝 (max s 0)) := by
  have lim (c : ℝ) (h : ∀ᶠ n in atTop, g n = c) : Tendsto a atTop (𝓝 c) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have y := t.const_mul 2
    rw [mul_zero] at y
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds y
      (Eventually.of_forall fun n => dist_nonneg) ?_
    filter_upwards [h] with n j
    rw [Real.dist_eq,← j]; exact b n
  rcases lt_trichotomy s 0 with h|h|h
  · have j := lim 0 (by
      filter_upwards [t.eventually (gt_mem_nhds (neg_pos.mpr h))] with n k
      exact l n (by linarith))
    simpa only [max_eq_right h.le,mul_zero] using j.const_mul s
  · simp [h]
  have j := lim 1 (by
    filter_upwards [t.eventually (gt_mem_nhds h)] with n k
    exact r n k.le)
  simpa only [max_eq_left h.le,mul_one] using j.const_mul s

/-- A single sequence of admissible tests captures the complete positive
part, even in the presence of grazing directions. -/
theorem selector (j : Chart A X) {K : Set Incident} (k : IsCompact K) (d : Cuts.Regular D)
    (Y : SI.System W) (i : Fin 4) (σ : ℝ) :
    ∃ u : ℕ → Transition.Jet Kinetic.State,
      (∀ n, u n ∈ tests Y i) ∧ (∀ n s, s ∈ chamber D Y i 0 10 → (u n).1 s ∈ Icc (0:ℝ) 1) ∧
      (∀ n s, s ∈ K → (u n).1 (mark X s) ∈ Icc (0:ℝ) 1) ∧
      ∀ s ∈ K, Tendsto (fun n => j.speed i σ s * (u n).1 (mark X s)) atTop
        (𝓝 (max (j.speed i σ s) 0)) := by
  let e := fun n : ℕ => 1/((n:ℝ)+1)
  have p (n : ℕ) : 0 < e n := by unfold e; positivity
  have f : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have m : IsCompact (chamber D Y i 0 10) :=
    isCompact_Icc.prod (d.bd.isCompact_closure.prod (isCompact_closedBall _ _))
  have h := m.union (k.image j.mark_cont)
  choose g b w using fun n => j.ramp k i σ (p n)
  choose u a c using fun n => bounded_test Y i h (g n) (b n) (p n)
  refine ⟨u,a,fun n s z => (c n s (Or.inl z)).1,
    fun n s z => (c n _ (Or.inr ⟨s,z,rfl⟩)).1,?_⟩
  intro s z
  exact select_limit (fun n => (c n _ (Or.inr ⟨s,z,rfl⟩)).2)
    (fun n => (w n s z).1) (fun n => (w n s z).2) f

end Chart

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
