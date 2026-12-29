/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointNeutral

/-! # Birth disintegration of the enlarged Brownian history measure -/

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

variable {P : Parameters} {u : Mild.Cell} {M L : ℝ} {b : Calibrated}
    {D W : Set Space} {y : SI.System W} {i : Fin 4} {a : ℝ → Space → Mild.Cell}


variable {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}

def entryState (z : Book) : State := z first

theorem entry_meas : Measurable entryState := measurable_pi_apply _

/-- A path has a positive start time precisely when it is created
after the initial sample, up to a null set. -/
def started (F : Measure Book) :=
  (enlargedLaw F).restrict {z | 0 < (entryState z.1).1}

/-- Net creation. For neutral particles this is already gross birth. -/
def created (D : Set Space) (y : SI.System W) (i : Fin 4) :=
  weight (box D y i 0 10) (signed y i)

def sourceSlice (u : Cuts.Capped W) (t : ℝ) (x : Space) : Measure Space :=
  (PhaseMoment.cap u.R).withDensity (fun v => ENNReal.ofReal (u.S t x v))

theorem created_apply (D : Set Space) (y : SI.System W) (i : Fin 4)
    {T : Set State} (s : MeasurableSet T) :
    created D y i T = ∫⁻ t in Ioc (0:ℝ) 10, ∫⁻ x in D,
      sourceSlice (y.u i) t x ((fun z => (t,x,z)) ⁻¹' T) :=
  split D (ν:=PhaseMoment.cap (y.u i).R) (f:=fun z => ENNReal.ofReal (signed y i z))
    (signed_meas y i).ennreal_ofReal s

theorem after_start (d : Regular D) (y : SI.System W) (i : Fin 4) :
    ∀ᵐ z ∂created D y i, 0 < z.1 := by
  have := phase_finite d y i
  have k : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), 0 < t :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ h => h.1)
  have a : ∀ᵐ z ∂box D y i 0 10, 0 < z.1 := Measure.quasiMeasurePreserving_fst.ae k
  exact ae_iff.mpr (withDensity_absolutelyContinuous _ _ (ae_iff.mp a))

theorem started_entry (d : Regular D) (p : WeakSDE D y i F U) :
    (started F).map (entryState ∘ Prod.fst) = created D y i := by
  let E := {z : State | 0 < z.1}
  have m : MeasurableSet E := measurableSet_lt measurable_const measurable_fst
  have s : (sample D y i 0).restrict E = 0 := by
    rw [Measure.restrict_eq_zero,sample,Measure.map_apply
      (f:=Prod.mk (0:ℝ)) (measurable_const.prodMk measurable_id) m]
    simp [E,preimage]
  change ((enlargedLaw F).restrict ((entryState ∘ Prod.fst) ⁻¹' E)).map _ = _
  have h : F.map entryState = _ := p.entries
  rw [← Measure.restrict_map (entry_meas.comp measurable_fst) m,
    ← Measure.map_map entry_meas measurable_fst,p.projection,h,Measure.restrict_add,s,zero_add]
  exact Measure.restrict_eq_self_of_ae_mem (after_start d y i)

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
