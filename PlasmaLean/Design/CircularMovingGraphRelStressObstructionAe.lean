/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionAeEdge

/-! # Almost-everywhere pressure departure at all spatial resolutions -/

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
open scoped NNReal ENNReal RealInnerProductSpace
open StressObstruction

namespace Device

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

/-- The same positive scalar error threshold works at almost every
time and on every length scale. For each such time and scale the
affected volume is bounded below uniformly over all boundary points.
The result concerns a third of the uncentred charged momentum trace.
The threshold may depend on the run. -/
theorem Record.ae_active_boundary (rec : d.Record p o draw E₀ B₀ Z F r)
    (he : 0 < ε) (ha : ∀ i, 0 ≤ α i) :
    ∃ η : ℝ, 0 < η ∧ ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 10), ∀ h : ℝ, 0 < h →
      ∃ m : ℝ, 0 < m ∧
      ∀ x₀ ∈ frontier (Dilation.back (SI.light*Λ) ⁻¹' closure (core d.v.S d.v.w)),
        ENNReal.ofReal m ≤ volume {z | z ∈ ball x₀ h ∧ Dilation.back (SI.light*Λ) z ∈ d.W ∧
          z ∈ collar d.v (SI.light*Λ) (SI.light*13) ∧
          η < |scalarSI r t z - scalarSI r 0 z|} :=
  ae_edge r d.wall d.field_continuous.measurable he rec.protected_core.positive
    (fun D => (SheetRun.cube_rates ha rfl D).2.2)

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
