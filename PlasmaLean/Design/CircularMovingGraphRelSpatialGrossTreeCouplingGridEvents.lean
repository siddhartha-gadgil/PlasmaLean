/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridBorel

/-! # Conditioning on events determined by the observed phase past -/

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
variable {w : Book → ℝ} {C : ℝ}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- Conditional kinetic identity on any Borel event determined by the
history through the start of the interval. -/
theorem event (h : a ≤ b) (g : u ∈ tests y i) {V : Set Book} (m : MeasurableSet V)
    (known : ∀ z, through a z ∈ V ↔ z ∈ V) :
    (∫ z in V, u.1 (z b) ∂P) - (∫ z in V, u.1 (z a) ∂P) =
      ∫ z in Prod.fst ⁻¹' V ∩ during (instant a) (instant b), u.2.1 z.2 ∂Q := by
  let w := V.indicator (fun _ => (1 : ℝ))
  have v (x : Book) : ‖w x‖ ≤ 1 := by
    by_cases e : x ∈ V <;> simp [w,e]
  have q := p.conditioned h g (measurable_const.indicator m) v
  have r (c : Stamp) : (fun z => w (through a z) * u.1 (z c)) =
      V.indicator (fun z => u.1 (z c)) := by
    funext z
    by_cases e : z ∈ V <;> simp [w,known,e]
  have s : (fun z : Marked => w (through a z.1) * u.2.1 z.2) =
      (Prod.fst ⁻¹' V).indicator (fun z => u.2.1 z.2) := by
    funext z
    by_cases e : z.1 ∈ V <;> simp [w,known,e]
  change (∫ z, w (through a z) * u.1 (z b) ∂P) - (∫ z, w (through a z) * u.1 (z a) ∂P) =
    ∫ z in during (instant a) (instant b), w (through a z.1) * u.2.1 z.2 ∂Q at q
  rwa [r b,r a,s,integral_indicator m,integral_indicator m,
    integral_indicator (measurable_fst m),Measure.restrict_restrict (measurable_fst m)] at q

/-- Occupation on a known event is the expected increase of the clipped clock. -/
theorem elapsed_event (h : a ≤ b) {V : Set Book} (m : MeasurableSet V)
    (known : ∀ z, through a z ∈ V ↔ z ∈ V) :
    Q.real (Prod.fst ⁻¹' V ∩ during (instant a) (instant b)) =
      (∫ z in V, (z b).1 ∂P) - (∫ z in V, (z a).1 ∂P) := by
  have q := p.event h (time_mem y i (α:=id) contDiff_id) m known
  simpa [setIntegral_const,smul_eq_mul] using q.symm

/-- Total occupation of an interval is the expected clock increase. -/
theorem elapsed (h : a ≤ b) :
    Q.real (during (instant a) (instant b)) = ∫ z, ((z b).1 - (z a).1) ∂P := by
  have e := p.elapsed_event h MeasurableSet.univ (fun _ => Iff.rfl)
  have d (a : Stamp) : Integrable (fun z => (z a).1) P :=
    p.value_int (time_mem y i (α:=id) contDiff_id) a
  rw [integral_sub (d b) (d a)]
  simpa using e

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
