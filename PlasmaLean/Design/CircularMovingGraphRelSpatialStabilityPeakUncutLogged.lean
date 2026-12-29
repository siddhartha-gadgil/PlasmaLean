/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakUncutAccuracy

/-! # The same measured history and every survey after restoration -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


open Pulse
namespace CompleteRun


namespace Restoration
open Stability Pulse.Spatial

variable {F Λ tol C ε : ℝ} {p : 0 ≤ P.A+10*N} {hi : Collision.A+7000 ≤ F}
    {s : Sensors} {W : Set Space}
    {m : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}
    (z : Restoration m.run p hi) (fl : L ≤ F)

def measured : MeteredRun v H x y ε P P₀ R N Q L (Sensors.radial _ p F hi) rate W C Λ tol where
  run := z.complete fl m.traces
  cells := m.cells
  traces := z.traces fl m.traces
  clear := m.clear
  system := m.system
  certified := by
    refine ⟨m.certified.thermal,m.certified.rate_eq,?_⟩
    intro t ht
    filter_upwards [m.certified.fields t ht] with x h i
    specialize h i
    rw [← z.field] at h
    exact h
  valid := m.valid

/-- All original launches, including any that did not survive the
regularization, are retained. Hence each protected past domain is
exactly the same before and after the change of observer. -/
theorem guards {B : Set Space} {l u θ : ℝ} (q : Survey v W B l u Λ) :
    Guard q θ (z.measured fl).run ↔ Guard q θ m.run := by
  have k (n : ℕ) : ((z.measured fl).run.run n).w = (m.run.run n).w := z.launch n
  have b (n : ℕ) : ((z.measured fl).run.run n).base = (m.run.run n).base := z.base n
  simp only [Guard,Protected,k,b]

theorem log {B : Set Space} {l u θ : ℝ} {ha : a.Sharp}
    (h : SurveyLog (z.measured fl) B l u θ ha) :
    SurveyLog m B l u θ ha := by
  intro q p safe
  obtain ⟨history,logged,b,pass⟩ := h q p safe
  have e := z.guards (θ:=θ) fl q
  exact ⟨history,logged,⟨b.powers,b.reserve,fun r hr k =>
    b.cuts r hr (k.imp_right e.mpr),fun k => b.transport (e.mpr k)⟩,pass⟩

end Restoration

end CompleteRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
