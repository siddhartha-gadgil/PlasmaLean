/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSnapshot

/-! # Vacuum in both protected plasma zones and uniqueness of continuous readings -/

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

def shieldMiddle (v : Device τ β) (W : Set Space) (w Λ : ℝ) :=
  expand Λ (outsideRegion v \ closure (inside v)) ∩ shield v W w Λ

theorem shieldMiddle_open : IsOpen (shieldMiddle v W w Λ) :=
  ((v.v.dom.oo.sdiff isClosed_closure).preimage
    (show Continuous (fun x : Space => Λ⁻¹ • x) by fun_prop)).inter shield_open

namespace BalancedPulse
variable (d : BalancedPulse b W S w Λ L F hi rate)

theorem shield_vacuum (t : ℝ) {U V : Set Space}
    (vac : VacuumField U (v.v.field v.H)) (o : IsOpen V)
    (sub : V ⊆ expand Λ U ∩ shield v W w Λ) : VacuumField V (d.magneticAt t) := by
  apply vacuum_restrict (d:=Λ) (k:=1) vac o (fun _ i => (sub i).1)
  rw [one_smul]
  exact (d.unchanged t).mono (sub.trans inter_subset_right)

theorem inner_vacuum (t : ℝ) : VacuumField (shieldInner v W w Λ) (d.magneticAt t) :=
  d.shield_vacuum t v.vac shieldInner_open Subset.rfl

theorem middle_vacuum (t : ℝ) : VacuumField (shieldMiddle v W w Λ) (d.magneticAt t) :=
  d.shield_vacuum t (v.v.vacuum_shell v.H) shieldMiddle_open Subset.rfl

/-- The a.e. field determines any continuous reading uniquely,
so that geometric consequences do not depend on choosing values on a torus. -/
theorem reading_eq (cover : Covers b y) (g : d.evolution.Traced z)
    (sg : Sample.Singular L rate) {t : ℝ} (ht : t ∈ Icc 0 10) {U : Set Space}
    (vac : VacuumField U (d.magneticAt t)) {B : Space → Space} (c : ContinuousOn B U)
    (ae : ∀ᵐ a ∂volume.restrict U, B a =
      readB (forced (field v d.width d.length) (fun s => -d.evolution.J s) t a) +
        v.H (Dilation.back Λ a)) : EqOn B (d.magneticAt t) U := by
  refine Measure.eqOn_of_ae_eq (μ:=volume) ?_ c vac.contDiffOn.continuousOn
    (by rw [vac.isOpen.interior_eq]; exact subset_closure)
  filter_upwards [ae,ae_restrict_of_ae (d.snapshot_ae cover g sg ht)] with a e f
  rw [e,← f]
  rfl

end BalancedPulse

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
