/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTimelineMomentum

/-! # The physical momentum equation with a conversion jump -/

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


def fastForce (s : FourTracks D y b P w α) (j : Fin 3) (t v : I) (z : Quadruple) :=
  (∫ r in Ioc (min t.val z.2.2.2) (min v.val z.2.2.2),
    pathDrift s.aSystem 3 z.2.1.1 r) j

def thermalForce (y : SI.System W) (j : Fin 3) (t v : I) (z : Converted) :=
  (∫ r in Ioc t.val v.val ∩ lived z.1.1, pathDrift y 3 z.1.1 r) j

def drift (s : FourTracks D y b P w α) (j : Fin 3) (t v : I) (z : Outcome) :=
  fastForce s j t v (prior z) + onThermal (thermalForce y j t v) z

theorem combined (q : Helium s) (e : t ≤ v) (j : Fin 3) :
    ∀ᵐ z ∂law q, momentum v z j - momentum t z j - drift s j t v z -
      jump (fun x => x j) t v z = residual s j t v z := by
  rw [law,ae_add_measure_iff]
  refine ⟨left_embed.ae_map_iff.mpr ?_,right_embed.ae_map_iff.mpr ?_⟩
  · filter_upwards with z
    change onFast v z j - onFast t z j - (fastForce s j t v z + 0) - 0 =
      (onFast v z j - onFast t z j - fastForce s j t v z) + 0
    ring
  filter_upwards [momentum_eq q] with z h
  rw [h j v,h j t,← passed_sub e j z]
  change _ - (fastForce s j t v z.2.1 + thermalForce y j t v z) - _ =
    (onFast v z.2.1 j - onFast t z.2.1 j - fastForce s j t v z.2.1) +
    (particleMomentum z.1.1 v.val j - particleMomentum z.1.1 t.val j - thermalForce y j t v z)
  ring

/-- The noise in the actual path equation is the sum of the stopped
fast noise and the thermal noise. The finite jump is kept explicit. -/
theorem equation (q : Helium s) (e : t ≤ v) (a : Observed t E) (j : Fin 3) :
    ∀ᵐ z ∂(law q).restrict E,
      momentum v z j - momentum t z j =
        drift s j t v z + jump (fun x => x j) t v z + noiseStep s j t v z := by
  filter_upwards [ae_restrict_of_ae (combined q e j),residual_eq q e a j] with z m h
  linarith

/-- When taking conditional means the reset momentum has mean zero.
The incoming momentum at each conversion is still subtracted. -/
theorem momentum_centered (p : Launch.Law s.aSystem 3 s.aDriver s.joint)
    (e : t ≤ v) (a : Observed t E) (j : Fin 3) :
    Centered q E (fun z => momentum v z j - momentum t z j - drift s j t v z -
      meanJump (fun x => x j) 0 t v z) := by
  refine ((noise_centered p e a j).add (reset_momentum a v j)).congr ?_
  filter_upwards [equation q e a j] with z h
  have k := jump_sub (fun x => x j) 0 t v z
  simp only [sub_zero] at k
  simp only [h]
  linarith

end Timeline

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
