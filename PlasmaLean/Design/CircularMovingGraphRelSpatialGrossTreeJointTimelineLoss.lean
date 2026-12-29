/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTimelineSpace

/-! # The measured conversion loss is the actual particle energy drop -/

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


def dropKEV (z : Converted) :=
  shellK Collision.A (Helium.before z.2.1) - shellK Collision.A (Helium.after z)

theorem loss_value {z : Converted} (h : Boundary z) (t : ℝ) :
    loss (Sum.inr z) t = if z.2.1.2.2.2 < t then Fusion.keV * dropKEV z else 0 := by
  unfold loss
  simp only [Sum.elim_inr,splitAt,particleEnergy,h.entry,dropKEV,mul_sub]
  rfl

theorem loss_rate (q : Helium s) (d : Regular D) (g : Operation.Cells P M L w) :
    ∀ᵐ z ∂q.joint, dropKEV z ∈ Ioo 900 7000 ∧
      ∀ t, loss (Sum.inr z) t = if z.2.1.2.2.2 < t then Fusion.keV * dropKEV z else 0 := by
  filter_upwards [boundary q d,q.cooling g] with z h u
  exact ⟨u.2.2.2,loss_value h⟩

theorem loss_mono (q : Helium s) (d : Regular D) (g : Operation.Cells P M L w) :
    ∀ᵐ z ∂law q, Monotone (loss z) ∧ ∀ t, loss z t = 0 ∨
      loss z t ∈ Ioo (Fusion.keV * 900) (Fusion.keV * 7000) := by
  rw [law,ae_add_measure_iff]
  refine ⟨left_embed.ae_map_iff.mpr (ae_of_all _ fun _ =>
    ⟨monotone_const,fun _ => Or.inl rfl⟩),right_embed.ae_map_iff.mpr ?_⟩
  have b : 0 < Fusion.keV := by norm_num [Fusion.keV]
  filter_upwards [loss_rate q d g] with z h
  have p := mul_lt_mul_of_pos_left h.1.1 b
  have k := mul_lt_mul_of_pos_left h.1.2 b
  constructor
  · intro t v e
    rw [h.2,h.2]
    by_cases j : z.2.1.2.2.2 < t
    · simp [j,j.trans_le e]
    have r : 0 ≤ Fusion.keV * dropKEV z := le_trans (by positivity) p.le
    by_cases l : z.2.1.2.2.2 < v <;> simp [j,l,r]
  intro t
  rw [h.2]
  split
  · exact Or.inr ⟨p,k⟩
  exact Or.inl rfl

open scoped Classical

theorem loss_jump (q : Helium s) (d : Regular D) :
    ∀ᵐ z ∂law q, ∀ t v : I, t ≤ v → loss z v.val - loss z t.val =
      -(Fusion.keV * jump (shellK Collision.A) t v z) := by
  rw [law,ae_add_measure_iff]
  refine ⟨left_embed.ae_map_iff.mpr ?_,right_embed.ae_map_iff.mpr ?_⟩
  · exact ae_of_all _ fun _ _ _ _ => by simp [loss,jump,onThermal]
  filter_upwards [boundary q d] with z h t v e
  rw [loss_value h,loss_value h]
  by_cases a : z.2.1.2.2.2 < t.val
  · have l : z.2.1.2.2.2 < v.val := a.trans_le e
    simp [jump,onThermal,during,a,l,not_le.mpr a]
  have k := not_lt.mp a
  by_cases b : z.2.1.2.2.2 < v.val
  · simp [jump,onThermal,during,a,k,b,dropKEV]
    ring
  simp [jump,onThermal,during,a,b]

end Timeline

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
