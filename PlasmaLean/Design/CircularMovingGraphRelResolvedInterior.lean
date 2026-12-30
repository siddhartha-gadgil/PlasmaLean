/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedCellTrace

/-! # Exact charged stress and magnetic bulk stability in both protected plasma regions -/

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

/-- At a fixed kinetic time, pressure is measured by the actual five
charged populations. The work inequality and magnetic energy identity
apply to perturbations compactly supported in this open region. -/
structure Interior (U : Set Space) (p : ℝ) (E B : Space → Space) (f : Space → Cell) : Prop where
  electric : EqOn E 0 U
  vacuum : VacuumField U B
  stress : ∀ a ∈ U, ∀ X Y : Space, charged (f a) X Y = p * ⟪X,Y⟫
  stationary : Stress.Equilibrium U pulsePermeability (fun _ => p) B
  stable : ∀ γ ≥ 0, BulkStable U B (fun _ => p) pulsePermeability γ

namespace BalancedPulse
variable (d : BalancedPulse b W S w Λ L F hi rate)

theorem interior {U : Set Space} {p : ℝ} (t : ℝ) {f : Space → Cell}
    (k : 0 ≤ p) (s : U ⊆ shield v W w Λ) (h : VacuumField U (d.magneticAt t))
    (law : ∀ a ∈ U, ∀ X Y : Space, charged (f a) X Y = p * ⟪X,Y⟫) :
    Interior U p (d.E t) (d.B t) f := by
  have j := d.B_vacuum s h
  exact ⟨(d.E_off t).mono s,j,law,constant_equilibrium j _ _,
    fun _ pg => bulk_stable pulsePermeability_pos pg k j (fun _ _ => rfl)⟩

variable (cover : Covers b y) (g : d.evolution.Traced z) (sg : Sample.Singular L rate)
include cover g sg

theorem inner_stable {t : ℝ} (ht : t ∈ Icc 0 10) :
    Interior (shieldInner v W w Λ) 512696.52288 (d.E t) (d.B t) (d.cells y z t) := by
  refine d.interior t (by norm_num) inter_subset_right (d.inner_vacuum t) ?_
  intro a i X Y
  have m : a ∈ scaledInner v.v Λ := i.1
  rw [d.cells_off cover g sg ht i.2,unmixed,ite_eq_left m,charged_inventory x ht,mul_one]

theorem middle_stable {t : ℝ} (ht : t ∈ Icc 0 10) :
    Interior (shieldMiddle v W w Λ) 461426.870592 (d.E t) (d.B t) (d.cells y z t) := by
  refine d.interior t (by norm_num) inter_subset_right (d.middle_vacuum t) ?_
  intro a i X Y
  have m : a ∈ scaledOuter v.v Λ := i.1.1
  have n : a ∉ scaledInner v.v Λ := fun h => i.1.2 (subset_closure h)
  rw [d.cells_off cover g sg ht i.2,unmixed,ite_eq_right n,ite_eq_left m,charged_inventory y ht]
  norm_num

end BalancedPulse

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
