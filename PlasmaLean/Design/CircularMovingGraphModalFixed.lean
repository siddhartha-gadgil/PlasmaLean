/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A grounded modal field determined by both ends of a flight -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open Set MeasureTheory
open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Coordinates in a Dirichlet-orthonormal potential basis. -/
def fieldEnergy (a : V) := ‖a‖^2 / 2

def center (a b : V) := (2:ℝ)⁻¹ • (a+b)

/-- A single potential during the flight accounts exactly for the
quadratic field energy difference, including charge deposited on the wall. -/
theorem center_energy (a b : V) :
    ⟪center a b,a-b⟫ = fieldEnergy a - fieldEnergy b := by
  unfold center fieldEnergy
  rw [real_inner_smul_left,inner_add_left,inner_sub_right,inner_sub_right,
    real_inner_comm b a,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  ring

variable [FiniteDimensional ℝ V]

/-- The end charge is determined with the very field that drives the flight.
A bounded response suffices. There is no smallness condition on flight time. -/
theorem modal_fixed (a : V) (response : V → V) (c : Continuous response)
    {R : ℝ} (b : ∀ z, ‖response z‖ ≤ R) :
    ∃ z : V, z = center a (response z) ∧ ‖response z‖ ≤ R ∧
      ⟪z,a-response z⟫ + fieldEnergy (response z) = fieldEnergy a := by
  let F (x : V) := response (center a x)
  have h : Continuous F := c.comp (by unfold center; fun_prop : Continuous (center a))
  have p := (norm_nonneg _).trans (b a)
  have m : MapsTo F (Metric.closedBall 0 R) (Metric.closedBall 0 R) :=
    fun x _ => by simpa only [Metric.mem_closedBall,dist_zero_right] using b (center a x)
  obtain ⟨x,_,e⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (isCompact_closedBall (0 : V) R) (convex_closedBall _ _) (Metric.nonempty_closedBall.mpr p)
    h.continuousOn m
  have q : response (center a x) = x := e
  exact ⟨center a x,by rw [q],b _,by rw [q,center_energy,sub_add_cancel]⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
