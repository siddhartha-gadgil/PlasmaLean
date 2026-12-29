/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTimelineJump

/-! # The measured momentum on a helium path with a possible reset -/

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


def onFast (t : I) (z : Quadruple) :=
  particleMomentum z.2.1.1 (min t.val z.2.2.2)

/-- Read the active track. At a conversion instant we use the incoming
momentum, and at any later instant the physical thermal momentum. -/
def momentum (t : I) : Outcome → Space :=
  Sum.elim (onFast t) fun z => if z.2.1.2.2.2 < t.val then
    particleMomentum z.1.1 t.val else onFast t z.2.1

def passed (t : I) (j : Fin 3) (z : Converted) :=
  if z.2.1.2.2.2 < t.val then Helium.after z j - Helium.before z.2.1 j else 0

theorem pre_entry (q : Helium s) : ∀ᵐ z ∂q.joint, ∀ t : I, t.val ≤ z.2.1.2.2.2 →
    particleMomentum z.1.1 t.val = Helium.after z := by
  have l := q.thermal.toProcess.histories
  rw [← q.thermal.projection,← q.paths] at l
  have r := ae_of_ae_map measurable_fst.aemeasurable
    (ae_of_ae_map measurable_fst.aemeasurable l)
  filter_upwards [r,q.contact,q.inherited q.segments] with z h e u t b
  have m : (z.1.1 first).1 = z.2.1.2.2.2 :=
    (congrArg Prod.fst e).trans u.stop
  exact congrArg (fun x : State => x.2.2)
    (h.2.2.2.1 t.val ⟨t.property.1,b.trans_eq m.symm⟩)

theorem momentum_eq (q : Helium s) : ∀ᵐ z ∂q.joint, ∀ (j : Fin 3) (t : I),
    momentum t (Sum.inr z) j = onFast t z.2.1 j +
      (particleMomentum z.1.1 t.val j - Helium.after z j) + passed t j z := by
  filter_upwards [pre_entry q] with z b j t
  by_cases h : z.2.1.2.2.2 < t.val
  · have e : onFast t z.2.1 = Helium.before z.2.1 := by
      rw [onFast,min_eq_right h.le]
      rfl
    simp only [momentum,Sum.elim_inr,h,↓reduceIte,e,passed]
    ring
  simp [momentum,passed,h,b t (not_lt.mp h)]

open scoped Classical

theorem passed_sub (e : t ≤ v) (j : Fin 3) (z : Converted) :
    passed v j z - passed t j z = jump (fun x => x j) t v (Sum.inr z) := by
  by_cases h : z.2.1.2.2.2 < t.val
  · have l : z.2.1.2.2.2 < v.val := h.trans_le e
    simp [passed,h,l,jump,onThermal,during,not_le.mpr h]
  have k := not_lt.mp h
  by_cases a : z.2.1.2.2.2 < v.val <;> simp [passed,jump,onThermal,during,k,h,a]

end Timeline

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
