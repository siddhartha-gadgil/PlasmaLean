/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentBorel

/-! # Currents of living histories on arbitrary Borel subsets -/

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

namespace Gross.Current
open scoped Interval
open Gross.Clock Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}


def living (B E : Y → ℝ) := {p : ℝ × Y | p.1 ∈ Icc (B p.2) (E p.2)}

theorem living_measurable (b : Measurable B) (e : Measurable E) :
    MeasurableSet (living B E) :=
  (measurableSet_le (b.comp measurable_snd) measurable_fst).inter
    (measurableSet_le measurable_fst (e.comp measurable_snd))

def Represents (D : Set Space) (J : ℝ → Space → Space)
    (μ : Measure Y) (B E : Y → ℝ) (X : Y → ℝ → Space) :=
  ∀ C : Set (ℝ × Space), MeasurableSet C →
    (∫ p in living B E ∩ {p : ℝ × Y | (p.1,X p.2 p.1) ∈ C},
      deriv (X p.2) p.1 ∂slab μ 10) = ∫ p in C, J p.1 p.2 ∂slab (volume.restrict D) 10

theorem Evolution.represents (e : Evolution D W A M ρ S J)
    (h : SpatialLaw D ρ S μ B E X) (r : Matches D J μ X) : Represents D J μ B E X := by
  intro C c
  rw [← e.borel_apply h r c,← Measure.restrict_restrict (living_measurable h.birth h.stop),
    ← integral_indicator (living_measurable h.birth h.stop)]
  apply integral_congr_ae
  filter_upwards with p
  by_cases q : p ∈ living B E
  · exact indicator_of_mem q _
  rw [indicator_of_notMem q]
  exact (inactive (h.motion p.2) q).symm

/-- The full vector-measure claim and its explicit restriction to
living histories are witnessed by the same ensemble as the weak law. -/
def RealizedMeasure (D : Set Space) (ρ S : ℝ → Space → ℝ) (J : ℝ → Space → Space) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (μ : Measure Y) (B E : Y → ℝ) (X : Y → ℝ → Space),
    SpatialLaw D ρ S μ B E X ∧ Matches D J μ X ∧ histories μ X = observed D J ∧
      Represents D J μ B E X

theorem Evolution.as_measure (e : Evolution D W A M ρ S J) : RealizedMeasure D ρ S J := by
  obtain ⟨Y,m,μ,B,E,X,h,r⟩ := e.realize
  exact ⟨Y,m,μ,B,E,X,h,r,e.borel h r,e.represents h r⟩

end Gross.Current

namespace Device
open Gross.Current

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

theorem Record.current_measures (rec : d.Record p o draw E₀ B₀ Z F r) :
    Represented RealizedMeasure p.E r.system r.input.state.signals :=
  rec.represent Evolution.as_measure

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
