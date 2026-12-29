/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartTaggedOccupation

/-! # Reconstruction of the physical conversion measure from the genuine outlet -/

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

namespace Dilated

variable {z₀ : Book} {μ₀ : Measure Book} {ℓ : ℝ}

variable {ξ : ℝ → ℝ} {φ ψ : Space → ℝ}


theorem hazard_meas (m : Measurable a) (κ : ℝ) :
    Measurable (hazard κ a) :=
  (m.comp (contract_cont κ).measurable).div_const κ

theorem conversion_scale (p : 0 < κ) (m : Measurable a)
    (D : Set Space) (y : SI.System W) (i : Fin 4) :
    scaleCount κ (weight (occupied D y i 0 10) a) =
      weight (physicalStock κ D y i) (hazard κ a) := by
  let g := a ∘ contract κ
  have l : Measurable g := m.comp (contract_cont κ).measurable
  have e (x) : g (expand κ x) = a x := by
    unfold g
    rw [Function.comp_apply,contract_expand p]
  have h : (fun z => ENNReal.ofReal (hazard κ a z)) =
      ENNReal.ofReal κ⁻¹ • (fun z => ENNReal.ofReal (g z)) := by
    funext x
    rw [hazard,← inv_mul_eq_div,ENNReal.ofReal_mul (inv_nonneg.mpr p.le)]
    rfl
  rw [scaleCount,weight,density_map _ (expand_cont κ).measurable l e,weight,
    ← stock_image p,h,← Measure.coe_nnreal_smul,← Measure.coe_nnreal_smul,
    withDensity_smul_measure,withDensity_smul _ l.ennreal_ofReal,smul_smul]
  have k : ENNReal.ofReal (κ^3) * ENNReal.ofReal κ⁻¹ = ENNReal.ofReal (κ^2) := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ κ^3),show κ^3 * κ⁻¹ = κ^2 by field_simp]
  rw [show ((κ^3).toNNReal : ℝ≥0∞) = ENNReal.ofReal (κ^3) from rfl,k]
  rfl

def outlet (κ : ℝ) (z : Book) := expand κ (z last)
def converted (κ : ℝ) := {z | endTime κ z < κ*10}

theorem outlet_meas (κ : ℝ) : Measurable (outlet κ) :=
  (expand_cont κ).measurable.comp (measurable_pi_apply _)

theorem converted_meas (κ : ℝ) : MeasurableSet (converted κ) :=
  measurableSet_lt (measurable_const.mul (measurable_pi_apply _).fst) measurable_const

theorem outlet_density (q : Complete D y i a J F U r Q) (p : 0 < κ) :
    ((law κ Q).restrict (converted κ)).map (outlet κ) =
      weight (physicalStock κ D y i) (hazard κ a) :=
  (conversions q p).trans (conversion_scale p q.excursions.rate D y i)

end Dilated
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
