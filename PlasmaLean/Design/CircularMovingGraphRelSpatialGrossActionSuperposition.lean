/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionIndividual

/-! # Barycentric superposition for every measured particle and energy current -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Action
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}


/-- One and the same measure has the exact starts and stops, spatial
marginals, vector-current measure, action and prescribed individual
drift. This is a spatial statement for a density-current pair. -/
def RealizedDrift (D : Set Space) (ρ S : ℝ → Space → ℝ) (J : ℝ → Space → Space) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (μ : Measure Y) (B E : Y → ℝ) (X : Y → ℝ → Space),
    SpatialLaw D ρ S μ B E X ∧ Matches D J μ X ∧ Sharp D ρ J μ X ∧
    histories μ X = observed D J ∧ Current.Represents D J μ B E X ∧
    (∫ p, ‖pathSpeed X p‖^2 ∂Current.slab μ 10) = (∫ t in 0..10, power D ρ J t) ∧
    ∀ᵐ y ∂μ, Tracks ρ J (B y) (E y) (X y)

theorem Data.action_eq (e : Data D W A M ρ S J) (h : SpatialLaw D ρ S μ B E X)
    (r : Matches D J μ X) (l : Sharp D ρ J μ X) :
    (∫ p, ‖pathSpeed X p‖^2 ∂Current.slab μ 10) = ∫ t in 0..10, power D ρ J t := by
  rw [← live_bound h,← e.bulk_square h]
  exact integral_congr_ae ((e.rigid h r l).mono fun _ k => congrArg (fun v => ‖v‖^2) k)

theorem Data.superposition (e : Data D W A M ρ S J) : RealizedDrift D ρ S J := by
  obtain ⟨Y,m,ν,B,E,X,h,r,l⟩ := e.sharp_paths
  exact ⟨Y,m,ν,B,E,X,h,r,l,e.borel h r,e.represents h r,e.action_eq h r l,e.individual h r l⟩

end Gross.Action

namespace Device
open Gross.Action Gross.Current

variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

variable {frac joules : ℝ}


theorem Record.drift_paths (rec : d.Record p o draw E₀ B₀ Z F r) :
    Represented RealizedDrift p.E r.system r.input.state.signals :=
  rec.represent_density Gross.Action.Data.superposition

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
