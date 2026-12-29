/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedCellZones

/-! # Combining the launch and pointwise quiet regions in a single measurable trace -/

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
variable {τ β c e M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x e M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial MeteredRun LocalEnergy

namespace BalancedPulse
variable (d : BalancedPulse b W S w Λ L F hi rate)

/-- A canonical choice on the full launch and on every undisturbed
cell at each later time. Values in the disturbed region still belong
to the given weak trace with no regularity hypothesis. -/
def cells (y : Zone v.a c 0.9) (z : ℝ → Space → Cell) (t : ℝ) (a : Space) : Cell :=
  if t = 0 then d.origin a else
  if t ∈ Icc (0:ℝ) 10 ∧ a ∈ shield v W w Λ then unmixed x y Λ t a else z t a

theorem cells_initial (y : Zone v.a c 0.9) (z : ℝ → Space → Cell) :
    d.cells y z 0 = d.origin := by
  funext a
  rw [cells,ite_eq_left rfl]

theorem cells_meas (y : Zone v.a c 0.9) (g : d.evolution.Traced z) :
    StronglyMeasurable (Function.uncurry (d.cells y z)) := by
  refine StronglyMeasurable.ite ((measurableSet_singleton (0:ℝ)).preimage measurable_fst)
    ((d.origin_continuous.comp continuous_snd).stronglyMeasurable) ?_
  exact StronglyMeasurable.ite (measurableSet_Icc.prod shield_open.measurableSet)
    (unmixed_meas x y Λ) g.meas

variable (cover : Covers b y) (g : d.evolution.Traced z) (sg : Sample.Singular L rate)
include cover g sg

theorem cells_off {t : ℝ} (ht : t ∈ Icc 0 10) (q : a ∈ shield v W w Λ) :
    d.cells y z t a = unmixed x y Λ t a := by
  by_cases j : t = 0
  · rw [j,d.cells_initial]
    exact d.constant_initial cover g sg q
  rw [cells,ite_eq_right j,ite_eq_left ⟨ht,q⟩]

theorem cells_ae (t : ℝ) : d.cells y z t =ᵐ[volume] z t := by
  by_cases j : t = 0
  · rw [j,d.cells_initial]
    exact d.origin_at_zero g
  by_cases ht : t ∈ Icc (0:ℝ) 10
  · filter_upwards [d.local_piece cover g sg t ht] with p h
    by_cases i : p ∈ shield v W w Λ
    · rw [d.cells_off cover g sg ht i]
      exact (unmixed_of_local (h (shield_out i (by norm_num)))).symm
    rw [cells,ite_eq_right j,ite_eq_right (fun k => i k.2)]
  filter_upwards with p
  rw [cells,ite_eq_right j,ite_eq_right (fun k => ht k.1)]

theorem cells_bound (t : ℝ) (a : Space) :
    Restricted b.P.A b.N (Λ*b.R+10) L a (d.cells y z t a) := by
  rw [cells]
  split_ifs with h r
  · exact d.origin_bound a
  · exact d.open_bound g (t:=t) isOpen_ball (mem_ball_self one_pos)
      ((ae_restrict_iff' measurableSet_ball).mp (d.constant_ae cover g sg r.2 r.1))
  · exact ⟨g.box t a,g.fuel t a,g.support t a,g.spatial t a⟩

end BalancedPulse

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
