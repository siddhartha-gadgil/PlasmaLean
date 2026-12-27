/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphForwardMass

/-! # Inventory continuity across velocity kicks -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation


namespace Persist
open Metric



namespace Flights
open scoped RealInnerProductSpace Classical





open Liouville


variable {G : Vec3 → Vec3} {k : ℝ} {φ : ℝ → Phase → Phase} {U : Set Space}


open scoped ENNReal


theorem forward_join (f : ReversibleFlow k G φ) (h : ℝ) (n : ℕ) (β : ℝ) (en : Bool)
    {D : Set Space} (du : D ⊆ U) :
    forwardMass φ U h (n+1) 0 β en D = forwardMass φ U h n h β en D := by
  let g : Phase → ℝ≥0∞ := (loc ⁻¹' D).indicator 1
  have init : killedLeg φ U 0 g = g := by
    funext z
    unfold killedLeg
    rw [f.start]
    split
    · rfl
    · rename_i hz
      have out : z ∉ loc ⁻¹' D := by
        intro hm
        apply hz
        intro s hs
        rw [le_antisymm hs.2 hs.1,f.start]
        exact du hm
      exact (indicator_of_notMem out _).symm
  have even : fairFlip g = g := by
    funext z
    have e : g (flipVelocity z) = g z := by
      simp [g,indicator,loc]
    rw [fairFlip,e,← two_mul,← mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_mul]
  unfold forwardMass
  simp only [Function.iterate_succ_apply,Function.comp_apply]
  change (∫⁻ z, (killedLeg φ U h ∘ fairFlip)^[n]
    (killedLeg φ U h (fairFlip (killedLeg φ U 0 g))) z ∂_) = _
  rw [init,even]

end Flights
end Persist
end PlasmaLean.Circular.Construction.Flow
