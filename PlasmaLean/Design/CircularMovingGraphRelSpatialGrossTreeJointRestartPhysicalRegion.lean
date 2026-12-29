/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartPhysicalJacobian

/-! # The Jacobian of the position and momentum sample -/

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


def pairMap (κ : ℝ) : PairSpace → PairSpace := Prod.map (fun x => κ • x) id
def unpair (κ : ℝ) : PairSpace → PairSpace := Prod.map (Dilute.back κ) id

theorem pair_meas (κ : ℝ) : Measurable (pairMap κ) := by
  unfold pairMap
  fun_prop

theorem unpair_meas (κ : ℝ) : Measurable (unpair κ) := by
  unfold unpair Dilute.back
  fun_prop

theorem unpair_eq (p : 0 < κ) (x : PairSpace) : unpair κ (pairMap κ x) = x := by
  rcases x with ⟨x,y⟩
  simp [unpair,pairMap,Dilute.back,inv_smul_smul₀ p.ne']

theorem pair_map (p : 0 < κ) (D : Set Space) (y : SI.System W) (i : Fin 4) :
    (phaseBox D y i).map (pairMap κ) =
      ENNReal.ofReal (κ^3)⁻¹ • phaseBox (Dilute.region κ D) y i := by
  have m : Measurable (fun x : Space => κ • x) := by fun_prop
  rw [phaseBox,pairMap,← Measure.map_prod_map _ _ m measurable_id,
    Measure.map_id,spatial_map p,Measure.prod_smul_left]
  rfl

def scaledStock (κ : ℝ) (D : Set Space) (y : SI.System W) (i : Fin 4) (t : ℝ) :=
  (phaseBox (Dilute.region κ D) y i).withDensity (fun z =>
    ENNReal.ofReal (Dilute.pull κ κ⁻¹ (y.u i).f t z.1 z.2))

theorem stock_map (p : 0 < κ) (D : Set Space) (y : SI.System W) (i : Fin 4) (t : ℝ) :
    (κ^2).toNNReal • (phaseStock D y i 1 (t/κ)).map (pairMap κ) =
      scaledStock κ D y i t := by
  let g := density y i 1 (t/κ) ∘ unpair κ
  have m : Measurable g :=
    (density_meas y i (h:=1) contDiff_const _).comp (unpair_meas κ)
  have v (x : PairSpace) : g (pairMap κ x) = density y i 1 (t/κ) x := by
    unfold g
    rw [Function.comp_apply,unpair_eq p]
  rw [phaseStock,density_push (pair_meas κ) m v (sq_nonneg κ)
    (by positivity : 0 ≤ (κ^3)⁻¹) (pair_map p D y i),
    show κ^2 * (κ^3)⁻¹ = κ⁻¹ by field_simp]
  unfold scaledStock
  congr 1
  funext z
  simp [g,density,Cuts.part,unpair,Dilute.pull]

def liveSample (κ : ℝ) (D : Set Space) (y : SI.System W) (i : Fin 4) (t : ℝ) :=
  (scaledStock κ D y i t).map (Prod.mk t)

theorem scaled_sample (p : 0 < κ) (D : Set Space) (y : SI.System W) (i : Fin 4) (t : ℝ) :
    scaleCount κ (sample D y i (t/κ)) = liveSample κ D y i t := by
  rw [scaleCount,sample,Measure.map_map (expand_cont κ).measurable measurable_prodMk_left,
    liveSample,← stock_map p,Measure.map_smul _ measurable_prodMk_left.aemeasurable,
    Measure.map_map measurable_prodMk_left (pair_meas κ)]
  have b : expand κ ∘ Prod.mk (t/κ) = Prod.mk t ∘ pairMap κ := by
    funext x
    rcases x with ⟨x,y⟩
    simp [expand,pairMap,mul_div_cancel₀ _ p.ne']
  rw [b]

theorem active_density (q : Complete D y i a J F U r Q) (p : 0 < κ) (b : t ∈ Duration κ) :
    ((law κ Q).restrict {z | t ∈ Icc (launch κ z) (endTime κ z)}).map
      (fun z => phaseAt κ z t) = liveSample κ D y i t :=
  (active q p b).trans (scaled_sample p D y i t)

end Dilated
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
