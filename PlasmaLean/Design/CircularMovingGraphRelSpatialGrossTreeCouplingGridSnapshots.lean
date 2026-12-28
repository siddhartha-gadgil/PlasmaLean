/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridExpected

/-! # The measured signed-source equation at every real snapshot -/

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

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {g : State → ℝ} {z : Book} {v w : I}

/-- Include future births and past removals in the ledger. The common
frozen phases cancel from every forward equation exactly. -/
theorem snapshot_variation (d : Regular D) (p : KineticBalance D y i R)
    (h : t ∈ I) (j : u ∈ tests y i) :
    (∫ x, u.1 x ∂snapshot D y i t) - (∫ x, u.1 x ∂snapshot D y i 0) =
      ∫ x, u.2.1 x ∂occupied D y i 0 t := by
  have l : (0:ℝ) ∈ I := by norm_num [I]
  have v := forward d p l h h.1
  have c := (v.regular _ j).1
  have := snapshot_finite d y i 0
  have := snapshot_finite d y i t
  have a := compact_int (compact d y i 0 10) (snapshot_inside d y i l) c
  have b := compact_int (compact d y i 0 10) (snapshot_inside d y i h) c
  rw [snapshot_start d y i h h.1] at a
  rw [snapshot_end d y i l h.1] at b
  obtain ⟨x,z⟩ := integrable_add_measure.mp a
  obtain ⟨w,_⟩ := integrable_add_measure.mp b
  rw [snapshot_start d y i h h.1,snapshot_end d y i l h.1,
    integral_add_measure w z,integral_add_measure x z,add_sub_add_right_eq_sub]
  exact v.balance _ j

/-- Equality of all scalar jet moments at each real pulse time between
the reconstructed process and the measured phase distribution. -/
theorem Ledger.snapshot_test (p : Ledger D y i univ P Q) (r : KineticBalance D y i R)
    (h : t ∈ I) (j : u ∈ tests y i) :
    (∫ z, u.1 (travel z t) ∂P) = ∫ x, u.1 x ∂snapshot D y i t :=
  sub_left_injective ((p.real_variation j h).trans (snapshot_variation p.regular r h j).symm)

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
