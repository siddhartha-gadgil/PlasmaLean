/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallFiniteFull

/-! # A uniform large-rate threshold on a fixed prepared pulse -/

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

open LaunchCap Pulse RelJump
open Rel.Kernel.Local.Reaction
variable {τ β e T P₀ R N Q L C₀ X : ℝ} {P : Parameters}
    {v : Device τ β} {p : 0 ≤ T} {s : Sensors}
    {w Λ : ℝ} {pw : 0 < w} {pl : 0 < Λ}
    {cut : (Fin 6 → ℝ) → ℝ}

open SheetRun Pulse.Retarded Pulse.Retarded.Tail

open Pulse.Discrepancy.Exterior Pulse.Exterior Column
open Pulse.Discrepancy Pulse.Transport Pulse.Discrepancy.Comparison

/-- Choose a single charged rate floor and aperture tolerance before all
six coefficients. The angular jump must also obey the rate-dependent cut. -/
theorem FixedCommon.rapid_span
    (prior : FixedCommon v pw pl e T p P P₀ R N Q L s (fun a => ∀ i, 0 ≤ a i) C₀ X cut)
    (px : 0 ≤ X) (slack : Q + T*(‖charges e‖ * X) < L)
    (bd : LaunchCap.Bounds v.v v.H C₀) (ql : Q < L) (pq : 1 ≤ Q) (hq : P₀ ≤ Q)
    (f₀ : Total) :
    ∃ H > (0:ℝ), ∃ h > (0:ℝ), ∀ α : Fin 6 → ℝ,
      (∀ i, 0 ≤ α i) → (∀ i, charges e i ≠ 0 → H ≤ α i) →
      ∀ {ε δ : ℝ} {k : MaxwellGroup.Kernel},
      k.UnitAt ε → 0 < ε → ε ≤ h → 0 < δ → δ ≤ h → δ ≤ cut α →
      ∀ r : Run v pw pl e T p P P₀ R N Q L s f₀ k (cube_meas α) δ, r.time = T := by
  by_contra! bad
  let h (n : ℕ) := 1 / ((n:ℝ) + 1)
  have ph (n : ℕ) : 0 < h n := by unfold h; positivity
  have lim : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose α nα fast ε δ k unit pe se pd sd cut' r stop using fun n : ℕ =>
    bad ((n:ℝ)+1) (by positivity) (h n) (ph n)
  have rapid (i : Fin 6) (hi : charges e i ≠ 0) :
      Tendsto (fun n => α n i) atTop atTop :=
    tendsto_atTop_mono (fun n => (lt_add_one (n:ℝ)).le.trans (fast n i hi))
      tendsto_natCast_atTop_atTop
  have e₀ : Tendsto ε atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun n => (pe n).le) se
  have d₀ : Tendsto δ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun n => (pd n).le) sd
  obtain ⟨n,t,_⟩ := (prior.rapid_full px slack bd ql pq hq nα cut' r rapid unit e₀ pd d₀).exists
  exact stop n t

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
