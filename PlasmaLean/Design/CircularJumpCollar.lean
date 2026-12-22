/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpWindow
public import PlasmaLean.Design.CircularJumpStraight
public import PlasmaLean.Design.CircularShellBalanceConstruction

/-! # An exact small second jump with controlled exterior period -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open Stress PhaseData

def JumpWindow (K B : Map3) (ω β γ : ℝ) :=
  ∃ r C δ e : ℝ, 0 < r ∧ 0 < C ∧ 0 < δ ∧ 0 < e ∧
    ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ x ∈ CoilControl.patch ω (2*γ) 1, |x-ω| ≤ a*e/2 →
      ∃ b : ℂ → ℂ, DifferentiableOn ℂ b (ball 0 (a*δ)) ∧
      (∀ v ∈ ball (0:ℂ) (a*δ), ‖b v-β‖ ≤ a*C) ∧
      ∀ t : ℝ, 0 ≤ t → t < a*δ → ∃ tr : WindingTrace K B t x r (b t).re, tr.HasCollar

theorem jump_window {R z : ℝ → ℝ → ℝ} {B : Map3} {ω β γ : ℝ}
    (i : EmbeddedTorus R z) (h : MarkedSeed (torusMap R z) B ω β)
    (pg : 0 < γ) (lg : γ ≤ 1) : JumpWindow (torusMap R z) B ω β γ := by
  obtain ⟨s⟩ := AffineSurface.of_marked h
  obtain ⟨r,pr,C,δ,e,pc,pd,pe,get⟩ := AffineSurface.window s pg lg
  refine ⟨r,C,δ,e,pr,pc,pd,pe,?_⟩
  intro a pa ha x hx near
  obtain ⟨b,ab,bd,go⟩ := get a pa ha x hx near
  refine ⟨b,ab,bd,?_⟩
  intro t pt lt
  obtain ⟨G,wind,af,aa⟩ := go t pt lt
  obtain ⟨tr,_⟩ := AffineSurface.realizeWithPotential h wind af aa
  exact ⟨tr,tr.collar h.ak i⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
