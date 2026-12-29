/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTimelineFlight

/-! # The energy equation and its conditional mean on observed histories -/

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


/-- Subtracting the particle's electric work, the centered reset energy
is the only fluctuation in this energy balance. The time of conversion
itself is not replaced by an expected count. -/
def workError (y : SI.System W) (t v : I) (z : Outcome) :=
  SI.kinetic 3 (momentum v z) - SI.kinetic 3 (momentum t z) -
    (∫ r in Ioc t.val v.val, power y z r) -
    Fusion.keV * meanJump (shellK Collision.A) 22.5 t v z

theorem conditional_work (q : Helium s) (d : Regular D)
    (e : t ≤ v) (a : Observed t E) : Centered q E (workError y t v) := by
  have h := jump_energy (q:=q) a v
  have b : Centered q E (fun z => Fusion.keV * (jump (shellK Collision.A) t v z -
      meanJump (shellK Collision.A) 22.5 t v z)) := by
    exact ⟨(Integrable.const_mul h.1 _),by rw [integral_const_mul,h.2,mul_zero]⟩
  refine b.congr ?_
  filter_upwards [ae_restrict_of_ae (flight q d),ae_restrict_mem a.meas] with z p k
  rw [workError,p.work t v (a.begun z k).2 e]
  ring

structure Physical (q : Helium s) : Prop where
  flight : ∀ᵐ z ∂law q, Flight y z
  cooling : ∀ᵐ z ∂q.joint, dropKEV z ∈ Ioo 900 7000 ∧
    ∀ t, loss (Sum.inr z) t = if z.2.1.2.2.2 < t then Fusion.keV * dropKEV z else 0
  cumulative : ∀ᵐ z ∂law q, Monotone (loss z) ∧ ∀ t, loss z t = 0 ∨
    loss z t ∈ Ioo (Fusion.keV * 900) (Fusion.keV * 7000)
  centered : ∀ t v : I, t ≤ v → ∀ E, Observed t E → Centered q E (workError y t v)

theorem physical (q : Helium s) (d : Regular D) (g : Operation.Cells P M L w) :
    Physical q :=
  ⟨flight q d,loss_rate q d g,loss_mono q d g,fun _ _ e _ a => conditional_work q d e a⟩

end Timeline

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
