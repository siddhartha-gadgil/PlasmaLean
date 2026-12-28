/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupGain

/-! # Pointwise comparison for the shifted physical reaction operator -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

namespace Supremum

open Rel.Kernel Rel.Kernel.Local
variable {P : Parameters} {u v : Cell} {δ L C : ℝ}


theorem raw_stable (P : Parameters) :
    Stable (fun _ : ℝ => Reaction.raw (p:=1) P (Or.inl rfl)) := by
  intro _ _ _
  obtain ⟨A,pa,a⟩ := outlet outlet_D P
  obtain ⟨B,pb,b⟩ := outlet outlet_T P
  obtain ⟨C,pc,c⟩ := outlet outlet_alpha P
  obtain ⟨D,pd,d⟩ := outlet outlet_neutron P
  refine ⟨A+B+C+D,by positivity,?_⟩
  intro u v δ _ _ _ _ _ j h
  apply all_species_ae
  intro i
  filter_upwards [a j h,b j h,c j h,d j h,
    species_ae (raw_ae P (Or.inl rfl) u) i,species_ae (raw_ae P (Or.inl rfl) v) i]
    with x m n o p l q
  rw [l,q]
  obtain ⟨u₀,u₁,u₂,u₃,u₄,u₅⟩ := net_slots P u x
  obtain ⟨v₀,v₁,v₂,v₃,v₄,v₅⟩ := net_slots P v x
  fin_cases i
  · change |Reaction.net P u (0,x)-Reaction.net P v (0,x)| ≤ _
    rw [u₀,v₀,show -Reaction.density P takeD u x - -Reaction.density P takeD v x =
      -(Reaction.density P takeD u x - Reaction.density P takeD v x) by ring,abs_neg]
    exact m.trans (mul_le_mul_of_nonneg_right (by linarith) j)
  · change |Reaction.net P u (1,x)-Reaction.net P v (1,x)| ≤ _
    rw [u₁,v₁,show -Reaction.density P takeT u x - -Reaction.density P takeT v x =
      -(Reaction.density P takeT u x - Reaction.density P takeT v x) by ring,abs_neg]
    exact n.trans (mul_le_mul_of_nonneg_right (by linarith) j)
  · change |Reaction.net P u (2,x)-Reaction.net P v (2,x)| ≤ _
    rw [u₂,v₂,sub_zero,abs_zero]
    positivity
  · change |Reaction.net P u (3,x)-Reaction.net P v (3,x)| ≤ _
    rw [u₃,v₃,sub_zero,abs_zero]
    positivity
  · change |Reaction.net P u (4,x)-Reaction.net P v (4,x)| ≤ _
    rw [u₄,v₄]
    exact o.trans (mul_le_mul_of_nonneg_right (by linarith) j)
  change |Reaction.net P u (5,x)-Reaction.net P v (5,x)| ≤ _
  rw [u₅,v₅]
  exact p.trans (mul_le_mul_of_nonneg_right (by linarith) j)

theorem reaction_stable (P : Parameters) (θ : Activation 1) :
    Stable (Mild.reaction P θ) := by
  exact (scalar P.loss).add ((raw_stable P).activate (fun _ => raw_zero P (Or.inl rfl))
    (r:=θ.value) (D:=1) θ.bound θ.lip)

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
