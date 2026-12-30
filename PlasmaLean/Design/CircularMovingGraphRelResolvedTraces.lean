/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedCover
public import PlasmaLean.Design.CircularMovingGraphRelOperationAgreement
public import PlasmaLean.Design.CircularMovingGraphRelEveryLocal

/-! # All-time kinetic representatives and uncut homogeneous sensors -/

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

variable {τ β c ε T M R P₀ K₀ w Λ N Q L F δ C₀ : ℝ}
    {v : Device τ β} {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {P : Parameters} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {e : ℝ} {k : MaxwellGroup.Kernel} {f₀ : Total} {u₀ : MaxwellGroup.State}

variable {pw : 0 < w} {pl : 0 < Λ} {p : 0 ≤ T} {P' : ℝ}
    {b : Space} {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell} {A : ℝ}
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior
open Average (Spacetime)

theorem Family.settings {u' : Mollifier.Traces v} {J : Mollifier.Gaps u'}
    (a : Family J x e K₀ 10) (m : M ≤ a.P.A) (h : P' ≤ a.P₀)
    (q : a.Q ≤ L) (fl : L ≤ F) (hi : Rel.Collision.A+7000 ≤ F) :
    Settings (Sensors.radial _ a.box F hi) a.P M P' L c := by
  obtain ⟨_,_,hc,hq,_,_,pn,pq,_⟩ := a.compatible
  refine ⟨hc,hq,h.trans (pq.trans q),
    m.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) pn)),m,rfl,?_⟩
  intro y hy
  exact Rel.Transfer.Window.outer_plateau _ a.box F y ((mem_closedBall_zero_iff.mp hy).trans fl)

namespace Solution

variable (d : Solution v pw pl e T p P P₀ R N Q L s rate f₀ T)

abbrev Traced (u : ℝ → Space → Cell) :=
  Every.Traces v.a.p P masses (charges e) rate T L (Λ*R+T) (P.A+T*N)
    d.g f₀ (field v pw pl) (v.H ∘ Dilation.back Λ) d.J u

theorem every (pm : 0 ≤ P.A+T*N) (sg : Sample.Singular L rate) : ∃ u, d.Traced u := by
  have h : Continuous (v.H ∘ Dilation.back Λ) :=
    v.field_continuous.comp (by unfold Dilation.back; fun_prop)
  exact d.whole.every d.positive pm h.measurable
    ((h.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall) masses_pos d.meas sg

end Solution

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
