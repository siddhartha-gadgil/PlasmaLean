/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTagged

/-! # Disintegrating at the matching phase of the thermal helium -/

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
set_option synthInstance.maxSize 256


variable (s : FourTracks D y b P w α)


abbrev Converted := Enlarged × ConversionMark

/-- All reaction histories whose fast-alpha interval ends before pulse
end receive a full thermal path from the same time, position and
redrawn momentum. Every thermal history is used. The kernel can see
the entry state of that history, but no later values. -/
structure Helium (s : FourTracks D y b P w α) where
  law : Measure Book
  driver : Fin 3 → I → Enlarged → ℝ
  thermal : WeakSDE D y 3 law driver
  starts : ∀ᵐ z ∂enlargedLaw law, 0 < (initialPhase z).1
  ends : ∀ᵐ z ∂enlargedLaw law, (exitState z.1).1 = 10
  all_fast : s.joint.map Prod.snd = s.alphas
  conversions : (Joint.conversions s.joint).map conversionPhase = slowed D s.aSystem b w
  kernel : Kernel State ConversionMark
  markov : IsMarkovKernel kernel
  previous : (tagged law kernel).map Prod.snd = (Joint.conversions s.joint).prod b.ash.law
  contact : ∀ᵐ z ∂tagged law kernel, initialPhase z.1 = newPhase z.2

theorem FourTracks.helium (d : Regular D) (g : Operation.Cells P M L w)
    (h : Thermal y b P w) (v : ∀ᵐ x, (s.aSystem.u 3).number 0 x = 0)
    (a : ∀ᵐ x, (y.u 3).number 0 x = 0) (p : WeakSDE D y 3 F U) :
    Nonempty (Helium s) := by
  have := p.finite
  have := s.alphaPaths.finite
  have : IsFiniteMeasure (conversions s.joint) := by unfold conversions; infer_instance
  have : StandardBorelSpace Book := inferInstance
  have : StandardBorelSpace Stochastic.WienerTriple := inferInstance
  have : StandardBorelSpace Enlarged := inferInstance
  have : StandardBorelSpace Piece := inferInstance
  have : StandardBorelSpace Mark := inferInstance
  have : StandardBorelSpace Linked := inferInstance
  have : StandardBorelSpace WithNeutron := inferInstance
  have : StandardBorelSpace Quadruple := inferInstance
  have : Nonempty Book := inferInstance
  have : Nonempty Stochastic.WienerTriple := inferInstance
  have : Nonempty Enlarged := inferInstance
  have : Nonempty Piece := inferInstance
  have : Nonempty Draw := by
    obtain ⟨x,_⟩ := (ae_of_all (trials (by norm_num : (15:ℝ) ∈ Icc 15 15.01)) fun _ => True.intro).exists
    exact ⟨x⟩
  have : Nonempty Mark := inferInstance
  have : Nonempty Linked := inferInstance
  have : Nonempty WithNeutron := inferInstance
  have : Nonempty Quadruple := inferInstance
  have : Nonempty ConversionMark := inferInstance
  have e : (enlargedLaw F).map initialPhase = created D y 3 := absent_entry p a
  obtain ⟨K,k,l,r⟩ := tag_law newPhase_meas (e.trans (s.all_thermal d g h v).symm)
  have j := after_start d y 3
  rw [← e] at j
  exact ⟨F,U,p,ae_of_ae_map initialPhase_meas.aemeasurable j,survives p (no_ash_sink g h D),
    s.all_fast d g v,s.all_conversions d g v,K,k,l,r⟩

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
