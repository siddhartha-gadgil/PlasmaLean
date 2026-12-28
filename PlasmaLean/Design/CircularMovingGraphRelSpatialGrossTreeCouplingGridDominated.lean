/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridPrimitive

/-! # A common integrable envelope for all stopping instants -/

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

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- The whole compensated path, including all sampled times, is controlled
by one integrable function of the observed history. -/
theorem real_bound (j : u ∈ tests y i) :
    ∃ H : Book → ℝ, Integrable H P ∧ ∀ᵐ z ∂P,
      (∀ t ∈ I, ‖compensatedAt u t z‖ ≤ H z) ∧
      (∀ a : Stamp, ‖corrected u a z‖ ≤ H z) ∧
      (∀ v : I, ‖realCorrected u v z‖ ≤ H z) := by
  have := p.finite
  obtain ⟨c,m,k⟩ := p.regularity j
  obtain ⟨C,l⟩ := (compact p.regular y i 0 10).exists_bound_of_continuousOn c.continuousOn
  obtain ⟨e,h⟩ := p.path_int m k
  let H : Book → ℝ := fun z => C + ∫ t in lived z, ‖u.2.1 (travel z t)‖
  refine ⟨H,(integrable_const C).add h,?_⟩
  filter_upwards [p.real_support,e,p.primitive j,p.real_value j] with z s d b q
  have a (t : ℝ) (v : t ∈ I) : ‖compensatedAt u t z‖ ≤ H z := by
    apply (norm_sub_le _ _).trans
    apply add_le_add (l _ (s.1 _ v))
    rw [along,← Measure.restrict_restrict measurableSet_Ioc]
    apply (norm_integral_le_integral_norm _).trans
    exact setIntegral_le_integral (show Integrable (fun x => ‖u.2.1 (travel z x)‖)
      (volume.restrict (lived z)) from d.norm) (ae_of_all _ fun _ => norm_nonneg _)
  exact ⟨a,fun v => by rw [b.2]; exact a _ v.property,
    fun v => by rw [q.1]; exact a _ v.property⟩

/-- The fully adapted real-time process is integrable at each time. -/
theorem real_int (j : u ∈ tests y i) (v : I) : Integrable (realCorrected u v) P := by
  obtain ⟨H,h,k⟩ := p.real_bound j
  exact h.mono' (((p.real_adapted j v).mono (available.le v)).aestronglyMeasurable)
    (k.mono fun _ e => e.2.2 v)

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
