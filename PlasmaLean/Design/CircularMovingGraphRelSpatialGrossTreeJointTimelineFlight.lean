/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTimelineLoss

/-! # Continuous spatial paths and the full electric-work equation -/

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


theorem Balance.derivative {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {x r : ℝ} {A B : ℝ → G} (h : Balance A B x r) (e : x ≤ r) :
    ∀ᵐ t ∂volume.restrict (Ioc x r), HasDerivAt A (B t) t := by
  have j := (intervalIntegrable_iff_integrableOn_Ioc_of_le e).mpr h.integrable
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [j.ae_hasDerivAt_integral,volume.ae_ne r] with t k l a
  have b := (k (uIcc_of_le e ▸ Ioc_subset_Icc_self a) x (by simp)).const_add (A x)
  apply b.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds a.1 (lt_of_le_of_ne a.2 l)] with u h'
  rw [intervalIntegral.integral_of_le h'.1,add_comm,← sub_eq_iff_eq_add]
  exact h.increment _ _ le_rfl h'.1 h'.2

/-- Position has no jump. Across a momentum reset, particle energy
plus the actual loss is absolutely continuous and its derivative is
the electric power along the actual history. -/
structure Flight (y : SI.System W) (z : Outcome) : Prop where
  time : birth z ∈ Ioo 0 10
  position_bound : LipschitzOnWith ⟨SI.light,Spatial.light_pos.le⟩
    (position z) (Icc (birth z) 10)
  continuous : ContinuousOn (position z) (Icc (birth z) 10)
  absolute : AbsolutelyContinuousOnInterval (position z) (birth z) 10
  motion : Balance (position z) (velocity z) (birth z) 10
  speed : ∀ t : I, velocity z t.val = SI.speed 3 (momentum t z)
  derivative : ∀ᵐ t ∂volume.restrict (Ioc (birth z) 10),
    HasDerivAt (position z) (velocity z t) t
  power : Balance (accounted z) (Timeline.power y z) (birth z) 10
  absolute_energy : AbsolutelyContinuousOnInterval (accounted z) (birth z) 10
  electric : ∀ᵐ t ∂volume.restrict (Ioc (birth z) 10),
    HasDerivAt (accounted z) (Timeline.power y z t) t
  energy : ∀ t : I, kinetic z t.val = SI.kinetic 3 (momentum t z)
  work : ∀ t v : I, birth z ≤ t.val → t ≤ v →
    SI.kinetic 3 (momentum v z) - SI.kinetic 3 (momentum t z) =
      (∫ r in Ioc t.val v.val, Timeline.power y z r) +
      Fusion.keV * jump (shellK Collision.A) t v z

theorem flight (q : Helium s) (d : Regular D) : ∀ᵐ z ∂law q, Flight y z := by
  have m := (forget q).quasiMeasurePreserving.ae (s.realized d).2
  filter_upwards [m,spatial q d,balances q d,active_momentum q d,loss_jump q d]
    with z k l r h b
  have a : birth z ∈ Ioo 0 10 := by
    have e : birth z = (markOf (prior z).1).1 := k.1.2.2.2.2.2.2.2.2.1
    rw [e]
    exact ⟨k.1.1,k.1.2.1⟩
  have w := work_derivative (f:=accounted z) a.2.le r.2.integrable
    (fun _ i => r.2.increment _ _ le_rfl i.1 i.2)
  have e (t : I) : kinetic z t.val = SI.kinetic 3 (momentum t z) := by
    rw [active_kinetic,h]
  refine ⟨a,l,l.continuousOn,?_,r.1,fun t => by rw [active_velocity,h],
    r.1.derivative a.2.le,r.2,w.1,w.2,e,?_⟩
  · apply LipschitzOnWith.absolutelyContinuousOnInterval
    rw [uIcc_of_le a.2.le]
    exact l
  intro t v x g
  have p := r.2.increment _ _ x g v.property.2
  rw [accounted,accounted,e,e] at p
  linarith [b t v g]

end Timeline

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
