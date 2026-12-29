/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTimelineTransfer

/-! # Transporting all measured weak generator tests to the joint law -/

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


open Stochastic

namespace Tags

variable {Y : Type} [m : MeasurableSpace Y]
    {K : Kernel State Y} [IsMarkovKernel K] {t v : I}
    {f : Enlarged × Y → ℝ} {X Z : I → Enlarged → ℝ}


variable [IsFiniteMeasure F] {M : I → Book → ℝ}

/-- The argument also applies to the merely integrable martingales
appearing in the weak formulation for arbitrary smooth test functions. -/
theorem martingale_weight (p : Martingale M available F) (e : t ≤ v)
    (a : Multiplier (past Y) (tagged F K) t f) :
    (∫ z, f z * M v z.1.1 ∂tagged F K) = ∫ z, f z * M t z.1.1 ∂tagged F K := by
  have b := (p.integrable v).comp_fst tripleLaw
  have c := (p.integrable t).comp_fst tripleLaw
  refine (weighted a b).trans (Eq.trans ?_ (weighted a c).symm)
  refine transfer_left (p.integrable v) (p.integrable t) ?_ (averaged a)
  intro g m
  have l := p.integrable v
  have h := condExp_mul_of_stronglyMeasurable_left m.adapted (m.integrable l) l
  change (∫ z, (g * M v) z ∂F) = ∫ z, (g * M t) z ∂F
  rw [← integral_condExp (f:=g * M v) (available.le t)]
  exact integral_congr_ae (h.trans (EventuallyEq.rfl.mul (p.condExp_ae_eq e)))

theorem martingale (p : Martingale M available F) :
    Martingale (liftLeft Y (original M)) (past Y) (tagged F K) := by
  have := tagged_finite F K
  let X := liftLeft Y (original M)
  have a : StronglyAdapted (past Y) X := by
    intro t
    have b : @Measurable Enlarged Book (enlargedPast t) (available t) Prod.fst :=
      @measurable_fst _ _ (available t) (triplePast t)
    exact (p.stronglyAdapted t).comp_measurable (b.comp (left Y t))
  have l (t : I) : Integrable (X t) (tagged F K) :=
    let b := (p.integrable t).comp_fst tripleLaw
    (preserving.integrable_comp b.aestronglyMeasurable).mpr b
  refine ⟨a,?_⟩
  intro t v e
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq ((past Y).le t) (l v)
    (fun _ _ _ => (l t).integrableOn) _ (a t).aestronglyMeasurable
  intro E m _
  have k : Multiplier (past Y) (tagged F K) t (E.indicator fun _ => 1) := by
    refine ⟨stronglyMeasurable_const.indicator m,1,Eventually.of_forall fun z => ?_⟩
    by_cases r : z ∈ E <;> simp [r]
  have j (u : I) :
      (∫ z, E.indicator (fun _ => (1:ℝ)) z * M u z.1.1 ∂tagged F K) =
      ∫ z in E, X u z ∂tagged F K := by
    rw [← integral_indicator ((past Y).le t E m)]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    by_cases r : z ∈ E <;> simp [r,X,liftLeft,original]
  exact (j t).symm.trans ((martingale_weight p e k).symm.trans (j v))

end Tags

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
