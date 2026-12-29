/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTagMartingale

/-! # Generator identities along the entire helium history -/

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


-- A conversion mark groups four histories with their Wiener drivers.
set_option synthInstance.maxSize 512


open Stochastic

namespace Timeline

variable {s : FourTracks D y b P w α} {q : Helium s} {t v : I} {j : Fin 3}


variable {E : Set Outcome} {f g : Outcome → ℝ}


variable {u₁ u₂ : Transition.Jet State}

/-- After conversion we may test the thermal path in the same
observable event used for the fast path. -/
theorem late_test (p : Martingale (realCorrected u₂) available q.law)
    (e : t ≤ v) (a : Observed t E) :
    Centered q E (onThermal fun z =>
      realCorrected u₂ v z.1.1 - realCorrected u₂ t z.1.1) := by
  have := q.markov
  have := q.thermal.finite
  have := q.finite
  have b : Martingale (liftLeft ConversionMark (original (realCorrected u₂)))
      Helium.history q.joint := Tags.martingale p
  refine thermal a.meas ((b.integrable v).integrableOn.sub (b.integrable t).integrableOn) ?_
  exact (integral_sub (b.integrable v).integrableOn (b.integrable t).integrableOn).trans
    (sub_eq_zero.mpr (b.setIntegral_eq e a.knows.2.1).symm)

def tested (u₁ u₂ : Transition.Jet State) (t v : I) (z : Outcome) :=
  changeOn (compensatedAt u₁) t v (prior z).2 +
    onThermal (fun x =>
      compensatedAt u₂ v.val x.1.1 - compensatedAt u₂ t.val x.1.1) z

theorem tests (p : Launch.Law s.aSystem 3 s.aDriver s.joint)
    (h : u₁ ∈ Kinetic.tests s.aSystem 3) (b : u₂ ∈ Kinetic.tests y 3)
    (e : t ≤ v) (a : Observed t E) :
    Centered q E (tested u₁ u₂ t v) := by
  have f := p.tests _ h _ _ e _ a.start
  have c := q.thermal.toProcess.equation _ b
  have l := late_test (q:=q) c.1 e a
  have r : Centered q E (onThermal fun x =>
      compensatedAt u₂ v.val x.1.1 - compensatedAt u₂ t.val x.1.1) := by
    refine l.congr (ae_restrict_of_ae ?_)
    have k := c.2
    rw [← q.thermal.projection,← q.paths] at k
    have j := ae_of_ae_map measurable_fst.aemeasurable
      (ae_of_ae_map measurable_fst.aemeasurable k)
    rw [law,ae_add_measure_iff]
    refine ⟨left_embed.ae_map_iff.mpr (ae_of_all _ fun _ => rfl),
      right_embed.ae_map_iff.mpr ?_⟩
    filter_upwards [j] with x m
    exact congrArg₂ (· - ·) (m.1 v) (m.1 t)
  refine (fast a f ?_).add r
  intro z k
  rw [changeOn,min_eq_right k.le,min_eq_right (k.le.trans e),sub_self]

end Timeline

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
