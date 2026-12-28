/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridFiltration

/-! # Continuous primitive of the actual SI drift and observation -/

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

/-- The cumulative time integral is continuous in its upper endpoint
despite the possible singular information in the generator. -/
theorem along_cont (h : IntegrableOn (fun t => g (travel z t)) (lived z)) :
    ContinuousOn (fun s => along g 0 s z) I := by
  have d : Integrable (fun t => g (travel z t)) (volume.restrict (lived z)) := h
  apply (d.continuous_primitive 0).continuousOn.congr
  intro s j
  dsimp only
  rw [along,← Measure.restrict_restrict measurableSet_Ioc,intervalIntegral.integral_of_le j.1]

/-- The expression with actual evaluation and the true time integral. -/
def compensatedAt (u : Transition.Jet State) (t : ℝ) (z : Book) :=
  u.1 (travel z t) - along u.2.1 0 t z


namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- On a single full-measure set the realized process is continuous and
agrees at all rational times with the earlier compensated process. -/
theorem primitive (j : u ∈ tests y i) :
    ∀ᵐ z ∂P, ContinuousOn (fun t => compensatedAt u t z) I ∧
      ∀ a : Stamp, corrected u a z = compensatedAt u (instant a) z := by
  have h := p.regularity j
  filter_upwards [p.continuous_paths,(p.path_int h.2.1 h.2.2).1,
    ae_all_iff.mpr (p.accrual_eq u.2.1)] with z e k r
  refine ⟨(h.1.comp_continuousOn e.1).sub (along_cont k),?_⟩
  intro a
  rw [corrected,compensatedAt,e.2,r]

/-- Every convergent sequence of rational observation times recovers the
same value of the compensated process on this one full-measure set. -/
theorem real_value (j : u ∈ tests y i) :
    ∀ᵐ z ∂P, (∀ v : I, realCorrected u v z = compensatedAt u v.val z) ∧
      Continuous (fun v : I => realCorrected u v z) := by
  filter_upwards [p.primitive j] with z h
  have m (v : I) : realCorrected u v z = compensatedAt u v.val z := by
    have t := (h.1 v.val v.property).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨approach_time v.property,
        Eventually.of_forall fun n => (approach v.val n).property⟩)
    exact (t.congr' (Eventually.of_forall fun n => (h.2 _).symm)).limUnder_eq
  exact ⟨m,(continuousOn_iff_continuous_domRestrict.mp h.1).congr (fun v => (m v).symm)⟩

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
