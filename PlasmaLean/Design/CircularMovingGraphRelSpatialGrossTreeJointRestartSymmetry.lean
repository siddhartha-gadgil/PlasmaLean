/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartReadingLaw

/-! # Symmetry of independent draws from two conditional laws -/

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


variable {Z X Y : Type} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    {ξ : Measure Z} {μ : Measure X} {ν : Measure Y}
    {k : Kernel Z X} {l : Kernel Z Y} [IsMarkovKernel k] [IsMarkovKernel l]
    {g : X → Z} {d : Y → Z}

theorem disintegration_test [IsFiniteMeasure ξ]
    (m : Measurable g) (q : ξ ⊗ₘ k = μ.map (fun x => (g x,x)))
    {A : Set X} (u : MeasurableSet A) {φ : Z → ℝ≥0∞} (j : Measurable φ) :
    (∫⁻ x in A, φ (g x) ∂μ) = ∫⁻ z, φ z * k z A ∂ξ := by
  let F := fun p : Z × X => A.indicator (fun _ => φ p.1) p.2
  have e : Measurable F := by
    change Measurable ((Prod.snd ⁻¹' A).indicator (φ ∘ Prod.fst))
    exact (j.comp measurable_fst).indicator (measurable_snd u)
  have l := Measure.lintegral_compProd (μ:=ξ) (κ:=k) e
  have s : Measurable (fun x => (g x,x)) := m.prodMk measurable_id
  rw [q,lintegral_map e s] at l
  rw [← lintegral_indicator u]
  refine Eq.trans ?_ (l.trans ?_)
  · apply lintegral_congr
    intro x
    by_cases i : x ∈ A <;> simp [F,i]
  apply lintegral_congr
  intro z
  exact (lintegral_indicator (μ:=k z) u (fun _ => φ z)).trans (setLIntegral_const _ _)

/-- Independent draws conditional on the common observation have the
same joint law in either order. No density or pointwise version of
conditional probabilities is required. -/
theorem relative_product_flip [IsFiniteMeasure ξ] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (m : Measurable g) (n : Measurable d)
    (q : ξ ⊗ₘ k = μ.map (fun x => (g x,x)))
    (v : ξ ⊗ₘ l = ν.map (fun y => (d y,y))) :
    μ ⊗ₘ l.comap g m = (ν ⊗ₘ k.comap d n).map Prod.swap := by
  apply Measure.ext_prod
  intro A B i j
  rw [Measure.map_apply measurable_swap (i.prod j),
    show Prod.swap ⁻¹' (A ×ˢ B) = B ×ˢ A from by ext p; exact and_comm,
    Measure.compProd_apply_prod i j,Measure.compProd_apply_prod j i]
  simp only [Kernel.comap_apply]
  rw [disintegration_test m q i (l.measurable_coe j),
    disintegration_test n v j (k.measurable_coe i)]
  exact lintegral_congr fun _ => mul_comm _ _
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
