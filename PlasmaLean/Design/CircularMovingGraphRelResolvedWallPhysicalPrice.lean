/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBudget

/-! # Uniform first wall contact estimates on the measured free pulse -/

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
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {D U : Set Space} {i : Fin 4} {E P : Measure Book}
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

/-- Coefficient of inverse angular strength, with physical gap δ in
metres. The data are fixed before any of the scattering strengths. -/
def price (b : Family J x (Spatial.chargeUnit ε) M 10) (S : ℝ → Ray.MatrixField)
    (w Λ L δ : ℝ) (i : Fin 4) :=
  WallDiffusion.coefficient L δ (entries b S w Λ i) (force b S w Λ L i)

/-- The launch and the kinetic aperture force strictly positive L. -/
theorem aperture (d : BalancedPulse b W S w Λ L F hi rate) : 0 < L := by
  obtain ⟨_,_,_,_,_,_,_,_,hc⟩ := b.compatible
  exact (show (0:ℝ) < 215000 by norm_num).trans_le ((le_max_left _ _).trans (hc.trans d.room.le))

variable {r : Measurement d} {s : SI.System univ} {δ : ℝ}

/-- All charges are those of the actual measured law. -/
theorem Global.frequency (g : Global r s) (i : Fin 4) :
    WallDiffusion.Rate s i (α i.castSucc.castSucc) := by
  intro p _
  rw [g.rate_eq]

/-- A bound for distinct path arrivals in an arbitrary target. This
includes every birth cohort of the selected species. No relation
between the gap and the pulse duration or observation radius is assumed. -/
theorem Global.arrivals (g : Global r s) (reg : Cuts.Regular D)
    (q : Process D s i P) (e : Process D s 2 E) (n : ∀ j, 0 ≤ α j)
    (p : 0 < α i.castSucc.castSucc) (h : 0 < α 2)
    (pos : 0 < δ) (sep : ∀ a ∈ U, ∀ z ∈ launchSet v w Λ, δ ≤ dist a z) :
    WallDiffusion.arrivals P U ≤ price b S w Λ L δ i / α i.castSucc.castSucc +
      WallBirth.bound b.P * 10 * (price b S w Λ L δ 2 / α 2) := by
  have k := launch_compact v w d.length
  obtain ⟨a,j,_⟩ := WallBirth.gap_barriers k pos sep
  exact WallDiffusion.uniform reg q e k pos sep g.gate.1 g.gate.2 (WallBirth.bound_pos _).le
    (g.initial D i j) (g.initial D 2 a) (aperture d) (g.support reg i) (g.support reg 2)
    p (g.frequency i) h (g.frequency 2) (g.budget reg q e n) (g.budget reg e e n)

/-- Positivity data for selecting rates prior to the path law. -/
theorem price_nonneg (r : Measurement d) (pos : 0 < δ) (i : Fin 4) :
    0 ≤ price b S w Λ L δ i := by
  have m : 0 ≤ share i := by unfold share; split_ifs <;> norm_num
  have c := count_pos r
  have k := WallBirth.bound_pos b.P
  exact WallDiffusion.coefficient_nonneg (aperture d) pos
    (show 0 ≤ entries b S w Λ i by unfold entries; positivity)
    (show 0 ≤ force b S w Λ L i by unfold force; positivity)

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
