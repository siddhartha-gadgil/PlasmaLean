/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnLaunch
public import PlasmaLean.Design.CircularMovingGraphRelGateControl
public import PlasmaLean.Design.CircularMovingGraphRelMildReaction

/-! # Uniform physical sources and sensors for planar launches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species
open scoped NNReal
open Kernel.Local.Reaction Rel.Transfer

namespace Column

/-- The source growth budget and reach are independent of the momentum stop.
Only the outer sensor needs to be adjusted for a wider observation window. -/
theorem prepare (e : ℝ) (d : Calibrated) (par : Parameters) {M P T : ℝ}
    (hm : 0 < M) (pt : 0 ≤ T) (hp : max 215000 Sensors.reach ≤ P) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ L : ℝ, ∃ s : Sensors,
      Nonempty (Source (charges e) T (par.loss + Sensors.shift par) M N P
        (combined par (s.theta d) (s.gain d par))) ∧
      M + T*N ≤ s.v.M ∧ Continuous s.w.χ ∧ Continuous s.v.χ ∧
      s.w.χ = Window.alphaGate ∧ ∀ y ∈ closedBall (0:Space) L, s.v.χ y = 1 := by
  obtain ⟨n,hn,bx⟩ := shifted_box par
  let N := n + Sensors.growth d par
  have nn : 0 ≤ N := add_nonneg hn (Sensors.growth_nonneg d par)
  refine ⟨N,nn,fun L => ?_⟩
  let R := max (Collision.A + 7000) L
  have pos : 0 ≤ M + T*N := add_nonneg hm.le (mul_nonneg pt nn)
  let s := Sensors.radial (M + T*N) pos R (le_max_left _ _)
  obtain ⟨_,_,⟨j⟩⟩ := reaction_term par (s.theta d) e
  let j' : SourceTerm (charges e) par.loss n 215000 (reaction par (s.theta d)) := {
    j with
    growth := hn
    box := fun t _ _ hu => bx (Or.inl rfl) (s.theta d) le_rfl t hu
    reach := fun t r hr u hu =>
      shifted_radius par u (Or.inl rfl) (s.theta d) par.loss t r hr hu }
  exact ⟨s,⟨(j'.add (s.term d par e)).source hm T hp⟩,le_rfl,
    Window.alphaGate_smooth.continuous,(Window.outerGate_smooth R).continuous,
    rfl,fun y hy => Window.outer_plateau _ pos R y
      ((mem_closedBall_zero_iff.mp hy).trans (le_max_right _ _))⟩

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
