/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingCovUpper

/-! # Conditional square identity and full-history drift weighting -/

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
variable {u' : Transition.Jet State} {V : Set Book}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- The centered second moment may be conditioned on any event of
the full past at the left endpoint. -/
theorem conditional_square (j : u ∈ tests y i) :
    LaterMoment P Q (fun x z => (u.1 z - u.1 x)^2) (squareRate y i u) := by
  have h := (p.regularity j).1
  have v := p.later ((closed y i).mul _ j _ j) (continuous_const (y:=(1 : ℝ)))
  have w := p.later j (show Continuous (fun x => -2 * u.1 x) from continuous_const.mul h)
  have k := p.later (closed y i).one (h.pow 2)
  apply ((v.add w).add k).congr
  · intro x z
    simp only [Transition.Jet.product,Transition.Jet.constant,Pi.pow_apply]
    ring
  intro x z
  simp only [squareRate,Transition.Jet.product,Transition.Jet.constant,Pi.zero_apply]
  ring

/-- Integrals can be restricted to arbitrary events of the whole
history, with possibly anticipative weights. This is an identity of
occupation measures only. -/
theorem event_weight (m : Measurable g) {w : Book → ℝ}
    (k : Integrable (fun z : Marked => w z.1 * g z.2) Q) (l : MeasurableSet V)
    (r s : ℝ) :
    (∫ z in Prod.fst ⁻¹' V ∩ during r s, w z.1 * g z.2 ∂Q) =
      ∫ z in V, w z * along g r s z ∂P := by
  have := p.finite
  obtain ⟨J,h,_,d⟩ := p.disintegrate
  rw [← d] at k
  have t : (Prod.fst ⁻¹' V ∩ during r s) = V ×ˢ slot r s := rfl
  rw [t,← d,Measure.setIntegral_compProd l (slot_meas _ _) k.integrableOn]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (p.along_eq d r s m)] with z q
  rw [← q]
  exact integral_const_mul _ _

theorem event_cov (j : u ∈ tests y i) (l : MeasurableSet V) (r s : ℝ) :
    (∫ z in Prod.fst ⁻¹' V ∩ during r s, rateCov y i u u z.2 ∂Q) =
      ∫ z in V, along (rateCov y i u u) r s z ∂P := by
  simpa using p.event_weight (p.rate_regular j j).1 (w:=fun _ => 1)
    (by simpa using p.rate_marked j j) l r s

/-- Twice the uncorrected change of observable, multiplied by the drift. -/
theorem change_prod (j : u ∈ tests y i) (a b : Stamp) :
    Integrable (fun z : Marked => 2 * (u.1 (z.1 b) - u.1 (z.1 a)) * u.2.1 z.2) Q ∧
    Integrable (fun z => 2 * (u.1 (z b) - u.1 (z a)) *
      along u.2.1 (instant a) (instant b) z) P := by
  have h := (p.regularity j)
  obtain ⟨C,k⟩ := (compact p.regular y i 0 10).exists_bound_of_continuousOn h.1.continuousOn
  let w := fun z : Book => 2 * (u.1 (z b) - u.1 (z a))
  have l : Measurable w := measurable_const.mul ((h.1.measurable.comp
    (measurable_pi_apply b)).sub (h.1.measurable.comp (measurable_pi_apply a)))
  have v : ∀ᵐ z ∂P, ‖w z‖ ≤ 2*(C+C) := by
    filter_upwards [p.inside] with z e
    unfold w
    rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (k _ (e b)) (k _ (e a)))) (by norm_num)
  exact ⟨(p.drift_int j).bdd_mul (l.comp measurable_fst).aestronglyMeasurable (p.lift v),
    (p.along_int h.2.1 h.2.2 _ _).bdd_mul l.aestronglyMeasurable v⟩

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
