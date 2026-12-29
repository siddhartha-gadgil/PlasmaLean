/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartPhysicalExistence

/-! # Dilated phase-time occupation and the conversion intensity -/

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


/-- Density relative to physical time, physical volume, and the same
momentum measure. -/
def physicalDensity (κ : ℝ) (y : SI.System W) (i : Fin 4) (x : State) :=
  Dilute.pull κ κ⁻¹ (y.u i).f x.1 x.2.1 x.2.2

def physicalStock (κ : ℝ) (D : Set Space) (y : SI.System W) (i : Fin 4) :=
  weight (box (Dilute.region κ D) y i 0 (κ*10)) (physicalDensity κ y i)

theorem physicalDensity_eq (κ : ℝ) (y : SI.System W) (i : Fin 4) :
    physicalDensity κ y i = fun x => κ⁻¹ * plasma y i (contract κ x) := by
  funext x
  simp [physicalDensity,Dilute.pull,Dilute.back,plasma,density,Cuts.part,contract]

theorem physicalDensity_meas (κ : ℝ) (y : SI.System W) (i : Fin 4) :
    Measurable (physicalDensity κ y i) := by
  rw [physicalDensity_eq]
  exact measurable_const.mul ((plasma_meas y i).comp (contract_cont κ).measurable)

theorem box_image (p : 0 < κ) (D : Set Space) (y : SI.System W) (i : Fin 4) :
    (box D y i 0 10).map (expand κ) =
      ENNReal.ofReal (κ^4)⁻¹ • box (Dilute.region κ D) y i 0 (κ*10) := by
  have e : expand κ = Prod.map (fun t => κ*t) (pairMap κ) := rfl
  have m : Measurable (fun t => κ*t) := by fun_prop
  have : SFinite (phaseBox D y i) := by unfold phaseBox; infer_instance
  have : SFinite (phaseBox (Dilute.region κ D) y i) := by unfold phaseBox; infer_instance
  rw [box,e,← Measure.map_prod_map _ _ m (pair_meas κ),temporal_map p,pair_map p,
    Measure.prod_smul_right,Measure.prod_smul_left,smul_smul,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (κ^3)⁻¹),
    show (κ^3)⁻¹ * κ⁻¹ = (κ^4)⁻¹ by field_simp]
  rfl

theorem stock_image (p : 0 < κ) (D : Set Space) (y : SI.System W) (i : Fin 4) :
    (κ^3).toNNReal • (occupied D y i 0 10).map (expand κ) =
      physicalStock κ D y i := by
  let g := plasma y i ∘ contract κ
  have l : Measurable g := (plasma_meas y i).comp (contract_cont κ).measurable
  have e (x) : g (expand κ x) = plasma y i x := by
    unfold g
    rw [Function.comp_apply,contract_expand p]
  rw [occupied,weight,density_push (expand_cont κ).measurable l e
    (by positivity : 0 ≤ κ^3) (by positivity : 0 ≤ (κ^4)⁻¹) (box_image p D y i),
    show κ^3 * (κ^4)⁻¹ = κ⁻¹ by field_simp,physicalStock,physicalDensity_eq]
  rfl

end Dilated
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
