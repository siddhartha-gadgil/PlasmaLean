/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeInstant

/-! # All phase observables simultaneously at almost every time -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {N : ℕ → FiniteMeasure Code} {Q : FiniteMeasure Code}
    {a : Schedule} {L : Filter ℕ}
variable {R : Measure (Tree.Path D)}
variable {A : Set ℝ} {U : Set (Space × Mark)}

/-- The exceptional times may depend on the choice of weight and species.
All Borel position, species, momentum and velocity tests share the same
conull set of times. -/
structure Simultaneous (D : Set Space) (y : SI.System W) (i : Fin 4)
    (h : Space → ℝ) (R : Measure (Tree.Path D)) : Prop extends Microscopic D y i h R where
  slices : ∀ᵐ t ∂period, KinematicAt R i t ∧ PhaseAt D y i h R t ∧
    VelocitySlice D (cloud y i h) t R birth death walk

theorem Microscopic.simultaneous (q : Microscopic D y i h R) : Simultaneous D y i h R := by
  refine ⟨q,?_⟩
  filter_upwards [q.byTime,q.snapshot] with t k b
  have j := q.phaseAt b
  exact ⟨k,j,j.velocity k⟩

end Gross.Tree

namespace Device
open Gross.Tree Gross.Splice Gross.Windows Gross.Join Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks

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


theorem Record.simultaneous_paths (rec : d.Record p o draw E₀ B₀ Z F r)
    (i : Fin 4) {h : Space → ℝ} (m : ContDiff ℝ ∞ h) (b : ∀ v, 0 ≤ h v) :
    ∃ R, Gross.Tree.Simultaneous p.E r.system i h R := by
  obtain ⟨R,k⟩ := rec.microscopic_paths i m b
  exact ⟨R,k.simultaneous⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
