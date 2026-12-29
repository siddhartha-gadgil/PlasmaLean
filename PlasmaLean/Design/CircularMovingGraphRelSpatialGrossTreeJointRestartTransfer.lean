/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartObserved

/-! # Reduction of the martingale problem to the observed phases -/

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

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


namespace Restart

variable {a₁ a₂ : ℝ → ℝ} {h : Space → ℝ} {c : Cuts.Capped W}


open Stochastic

variable {t : ℝ} {B : Set Enlarged} {f : State → ℝ≥0∞}


open Gross
set_option synthInstance.maxSize 256


variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

variable {G : Kernel State Run} [IsMarkovKernel G] {μ : Measure Arc} {E : Set Visit}

variable {s v u₀ : ℝ} {T : Set Run} {h₀ : Run} {n m : ℕ}

variable {j k : I} {u₁ : Transition.Jet State} {X : ℝ → Book → ℝ}

variable {g : State → ℝ} {H : Measure Run}

/-- Transfer a martingale to the phase filtration when its values can
be computed from phase observations alone. -/
theorem Complete.transfer (q : Complete D y i a J F U r Q)
    {X : I → Run → ℝ} {Y : I → Book → ℝ}
    (m : Martingale X (physicalHistory r Q) Q)
    (v : StronglyAdapted available Y) (l : ∀ j : I, X j =ᵐ[Q] Y j ∘ project) :
    Martingale Y available (Q.map project) := by
  have := q.joined.finite
  have p (j : I) : StronglyMeasurable (Y j) := (v j).mono (available.le j)
  have b (j : I) : Integrable (Y j) (Q.map project) :=
    (integrable_map_measure (p j).aestronglyMeasurable project_meas.aemeasurable).mpr
      ((m.integrable j).congr (l j))
  refine ⟨v,?_⟩
  intro j k e
  apply Filter.EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (available.le j) (b k)
    (fun _ _ _ => (b j).integrableOn) ?_ (v j).aestronglyMeasurable
  intro T h _
  have n (w : I) : (∫ z in T, Y w z ∂Q.map project) = ∫ x in project ⁻¹' T, X w x ∂Q := by
    rw [setIntegral_map (available.le j _ h) (b w).aestronglyMeasurable
      project_meas.aemeasurable]
    exact integral_congr_ae (ae_restrict_of_ae (l w).symm)
  rw [n,n]
  exact m.setIntegral_eq e (q.project_known j h)

def motionReadout (u : Transition.Jet State) (j : I) (z : Book) :=
  u.1 (travel z j.val) - observedDebit u.2.1 j z

def countReadout (j : I) : Book → ℝ :=
  {z : Book | (travel z j.val).1 < j.val}.indicator 1

def conversionReadout (a : State → ℝ) (j : I) :=
  countReadout j - observedDebit a j

theorem Dynamics.motionReadout_eq (d : Dynamics D y i h₀) (u : Transition.Jet State) (j : I) :
    motionReadout u j (project h₀) = kineticProcess u j h₀ := by
  rw [motionReadout,d.project_travel j.property,d.observedDebit_eq]
  rfl

theorem Dynamics.countReadout_eq (d : Dynamics D y i h₀) (j : I) :
    countReadout j (project h₀) = countBefore j h₀ := by
  have e : (travel (project h₀) j.val).1 < j.val ↔ finish h₀ < j.val := by
    rw [d.project_travel j.property,(d.all_phases _).2,max_lt_iff,min_lt_iff]
    simp only [lt_self_iff_false,false_or]
    exact ⟨And.right,fun l => ⟨d.interval.2.1.trans l,l⟩⟩
  simp only [countReadout,countBefore,indicator,mem_ofPred_eq,e,Pi.one_apply]
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
