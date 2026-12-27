/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInventory
public import PlasmaLean.Design.CircularMovingGraphDualIterate

/-! # Identification of interior inventory with the forward killed ensemble -/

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

theorem missed_survival (f : ReversibleFlow k G φ) (cg : ContDiff ℝ 1 G)
    (U : Set Space) (t : ℝ) (p : Phase → ℝ) (z : Phase) :
    ENNReal.ofReal (1 - missed φ U t p z) =
      backwardLeg φ U t (fun y => ENNReal.ofReal (1 - p y)) z := by
  unfold missed backwardLeg
  rw [show φ (-t) z ∈ survival φ U t ↔ z ∈ clearLeg φ U t from f.backward_survival cg t z]
  split <;> simp

theorem turns_survival (f : ReversibleFlow k G φ) (cg : ContDiff ℝ 1 G)
    (U : Set Space) (h : ℝ) (n : ℕ) :
    (fun z => ENNReal.ofReal (1 - turns φ U h n z)) =
      (fairFlip ∘ backwardLeg φ U h)^[n] 1 := by
  induction n with
  | zero => funext z; simp [turns]
  | succ n ih =>
    rw [Function.iterate_succ_apply',← ih]
    funext z
    simp only [turns,Function.comp_apply,fairFlip,← missed_survival f cg]
    have a := (deficit_probability f U h n h z).2
    have b := (deficit_probability f U h n h (flipVelocity z)).2
    unfold deficit at a b
    rw [show ∀ x y : ℝ, 1-(x+y)/2 = 2⁻¹*((1-x)+(1-y)) by intros; ring,
      ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add (sub_nonneg.mpr a)
      (sub_nonneg.mpr b),ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num

theorem inventory_dual (f : ReversibleFlow k G φ) (cg : ContDiff ℝ 1 G)
    {w : ℝ → ENNReal} (hw : Measurable w) (op : IsOpen U) (h t : ℝ) (n : ℕ)
    {g : Phase → ENNReal} (hg : Measurable g) :
    (∫⁻ z, g z * ENNReal.ofReal (1 - deficit φ U h n t z) ∂ensemble w) =
      ∫⁻ z, (killedLeg φ U h ∘ fairFlip)^[n] (killedLeg φ U t g) z ∂ensemble w := by
  simp only [deficit,missed_survival f cg,turns_survival f cg]
  exact f.dual_partial hw op h t n hg

end Flights
end Persist
end PlasmaLean.Circular.Construction.Flow
