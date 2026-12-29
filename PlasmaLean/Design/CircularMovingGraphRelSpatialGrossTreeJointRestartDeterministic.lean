/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartJet

/-! # Martingale cancellation at a fixed candidate clock time -/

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

theorem admitted_section (j : I) (w : ℝ) :
    MeasurableSet[Tags.past Run j] ((fun z => (z,w)) ⁻¹' admitted) :=
  measurableSet_le ((initialPhase_known j).fst.comp (Tags.left Run j)) measurable_const

theorem Uniformized.fixed_center (p : Uniformized D y i a F U)
    (l : u₁ ∈ Kinetic.tests y i) (e : j ≤ k) (G : Kernel State Run) [IsMarkovKernel G]
    (w : ℝ) (v : w ∈ I) (s : j.val ≤ w)
    {T : Set (Enlarged × Run)} (m : MeasurableSet[Tags.past Run j] T) :
    (∫ z in T, stepJet u₁ j k (z.1,w) ∂tagged F G) = 0 := by
  have := p.sde.finite
  have := tagged_finite F G
  let t : I := ⟨min k.val w,le_min k.property.1 v.1,(min_le_left ..).trans k.property.2⟩
  have h : j ≤ t := le_min (show j.val ≤ k.val from e) s
  have a := p.sde.toProcess.equation u₁ (show u₁ ∈ Kinetic.tests (system y) i from l)
  have b := Tags.martingale (K:=G) a.1
  let M := liftLeft Run (original (realCorrected u₁))
  have z : (∫ x in T, M t x - M j x ∂tagged F G) = 0 := by
    rw [integral_sub (b.integrable t).integrableOn (b.integrable j).integrableOn,
      b.setIntegral_eq h m,sub_self]
  refine Eq.trans (integral_congr_ae ?_) z
  filter_upwards [ae_restrict_of_ae ((tagged_books p G).quasiMeasurePreserving.ae a.2)] with x q
  rw [stepJet,min_eq_left s]
  exact congrArg₂ (· - ·) (q.1 t).symm (q.1 j).symm
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
