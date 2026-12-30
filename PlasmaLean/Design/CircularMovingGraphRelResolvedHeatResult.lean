/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatReport
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMeasuredTen

/-! # The controller crossover and the heat withdrawn on every positive prefix -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Mild Rel.Transfer Mollifier Column
open Mild.Pulse Flight Rel.Kernel.Local.Reaction PhaseData
open scoped Classical
open Spatial Cuts PhotonCost Withdrawal
namespace Removal

variable {τ β c e M w Λ L F t A B C : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S₀ : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b₀ : Family J x e M 10} {U : ℝ → Space → Cell}

variable (g : Radials b₀ y L hi)
variable (d : BalancedPulse b₀ W S₀ w Λ L F hi rate)

def difference (v : Device τ β) (P : Parameters) (U : ℝ → Space → Cell) (t : ℝ) :=
  cumulative U (Operation.extracted v.a.p P) univ t -
    cumulative U (Operation.deposit v.a.p) univ t

/-- The quantities in these inequalities are integrals over physical
space, in units of 10²⁰ particles or 10²⁰ keV. All four outputs and the
preparation refer to the same time traces. -/
structure Result (v : Device τ β) (P : Parameters) (U : ℝ → Space → Cell) : Prop where
  prepared : Setup.Paid U
  positive : 0 < electrons U
  crossing : Control.Crosses (difference v P U)
  lower : ∀ t ∈ Ioc (0:ℝ) 10, Lower (electrons U) t
    (cumulative U (Operation.extracted v.a.p P) univ t)
    (cumulative U (Operation.events v.a.p P) univ t)
    (cumulative U (Operation.deposit v.a.p) univ t)
    (cumulative U (Operation.radiation v.a.p) univ t)
  margin : ∀ t ∈ Ioc (0:ℝ) 10, 0.034 * electrons U * t <
    cumulative U (Operation.extracted v.a.p P) univ t +
    cumulative U (Operation.radiation v.a.p) univ t -
    cumulative U (Operation.deposit v.a.p) univ t

theorem Report.result {P : Parameters} (h : Report x y P Λ U) (a : Setup.Paid U) :
    Result v P U := by
  have p := mul_pos light_pos h.positive
  have j (t : ℝ) (m : t ∈ Ioc 0 10) :=
    robust x y (core_pos v p) (shell_nonneg v p) m h.launch
      (Withdrawal.Tracks.prefix h.exhaust (Ioc_subset_Icc_self m))
      (Withdrawal.Tracks.prefix h.events (Ioc_subset_Icc_self m))
      (Withdrawal.Tracks.prefix h.conversion (Ioc_subset_Icc_self m))
      (Withdrawal.Tracks.prefix h.radiation (Ioc_subset_Icc_self m))
  exact ⟨a,(j 1 (by norm_num)).1,
    reversal x y (core_pos v p) (shell_nonneg v p)
      (Withdrawal.Tracks.sub h.exhaust h.conversion),
    fun t m => (j t m).2.1,fun t m => (j t m).2.2⟩

/-- The minimum length is chosen before the measured pulse, the
correction, the time of observation and the duration of the prefix. -/
theorem measured {ε : ℝ} (b : Family J x (chargeUnit ε) M 10) (cover : Covers b y)
    (ql : b.Q < L) (lf : L ≤ F) (hi : Rel.Collision.A+7000 ≤ F) (w C : ℝ) :
    ∀ᶠ Λ : ℝ in atTop, ∀ {W S₀ rate K}
      {d : BalancedPulse b W S₀ w Λ L F hi rate}
      (r : Measurement d), Measured r y K C → Result v b.P r.cells := by
  obtain ⟨g⟩ := radials b cover ql lf hi
  filter_upwards [report g (C*(w+13))] with Λ h W S₀ rate K d r j
  exact (h d r.traces j.bulk).result (Setup.paid r.traces)

end Removal

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
