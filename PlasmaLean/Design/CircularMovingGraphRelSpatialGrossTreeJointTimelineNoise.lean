/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTimelineTests

/-! # Conditional noise and drift identities through conversion -/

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


def noiseStep (s : FourTracks D y b P w α) (j : Fin 3) (t v : I) (z : Outcome) :=
  stoppedNoise s.aSystem 3 j t v (prior z).2 +
    onThermal (fun x => noise y 3 j v x.1.1 - noise y 3 j t x.1.1) z

def thermalMotion (y : SI.System W) (j : Fin 3) (t v : I) (x : Converted) :=
  (particleMomentum x.1.1 v.val - particleMomentum x.1.1 t.val -
    ∫ r in Ioc t.val v.val ∩ lived x.1.1, pathDrift y 3 x.1.1 r) j

def residual (s : FourTracks D y b P w α) (j : Fin 3) (t v : I) (z : Outcome) :=
  residualMotion s.aSystem 3 j t v (prior z).2 + onThermal (thermalMotion y j t v) z

theorem noise_centered (p : Launch.Law s.aSystem 3 s.aDriver s.joint)
    (e : t ≤ v) (a : Observed t E) (j : Fin 3) :
    Centered q E (noiseStep s j t v) := by
  have := q.finite
  have h := (q.causal.integral j).martingale.adapted
  have b : Centered q E (onThermal fun z =>
      noise y 3 j v z.1.1 - noise y 3 j t z.1.1) := by
    refine thermal a.meas ((h.integrable v).integrableOn.sub (h.integrable t).integrableOn) ?_
    exact (integral_sub (h.integrable v).integrableOn (h.integrable t).integrableOn).trans
      (sub_eq_zero.mpr (h.setIntegral_eq e a.knows.2.1).symm)
  refine (fast a (p.physical j _ _ e _ a.start).1 ?_).add b
  intro z k
  rw [stoppedNoise,stopAt,stopAt,min_eq_right k.le,min_eq_right (k.le.trans e),sub_self]

theorem residual_eq (q : Helium s) (e : t ≤ v) (a : Observed t E) (j : Fin 3) :
    noiseStep s j t v =ᵐ[(law q).restrict E] residual s j t v := by
  have l := (forget q).quasiMeasurePreserving.ae q.segments
  have b : ∀ᵐ z ∂law q, onThermal (thermalMotion y j t v) z =
      onThermal (fun x => noise y 3 j v x.1.1 - noise y 3 j t x.1.1) z := by
    rw [law,ae_add_measure_iff]
    refine ⟨left_embed.ae_map_iff.mpr (ae_of_all _ fun _ => rfl),
      right_embed.ae_map_iff.mpr ?_⟩
    filter_upwards [q.causal.equation] with z h
    change thermalMotion y j t v z = _
    rw [thermalMotion,h.2.2 t v e,add_sub_cancel_left]
    rfl
  filter_upwards [ae_restrict_of_ae l,ae_restrict_of_ae b,ae_restrict_mem a.meas] with z h k d
  rw [noiseStep,residual,k,residual_noise h (a.begun z d).2 e]

end Timeline

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
