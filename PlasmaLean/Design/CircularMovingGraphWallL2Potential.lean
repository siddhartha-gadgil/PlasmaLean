/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Extend

/-! # Extension of the curvature terms to square-integrable heights -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i o : CurvedFace} {X Y A B : Map3} {K U V D W : Set Space}
    {l μ p q : ℝ} {f g : Label} {E : ℝ}
variable {m n H : ℝ} {J L : Label}

theorem potential_pairing (h : Square f) (c : Continuous J) :
    ⟪(mul_mem h c).toLp (fun q => f q * J q),h.toLp f⟫ = Load.potential J f := by
  rw [pairing,Load.potential]
  apply integral_congr_ae
  filter_upwards with q
  ring

theorem potential_tendsto (i : CurvedFace) (h : Square f) (c : Continuous J) :
    Tendsto (fun S => Load.potential J (truncate i f S)) atTop (𝓝 (Load.potential J f)) := by
  rw [← potential_pairing h c]
  exact ((truncate_product i h c).inner (𝕜 := ℝ) (truncate_tendsto i h)).congr'
    (Eventually.of_forall fun S => potential_pairing (truncate_mem i f S) c)

theorem potential_bound (h : Square f) (c : Continuous J)
    (bd : ∀ u : Label, Continuous u → -(m * weightedRow i u u) ≤ Load.potential J u) :
    -(m * weightedRow i f f) ≤ Load.potential J f :=
  le_of_tendsto_of_tendsto ((row_tendsto i h).const_mul m).neg (potential_tendsto i h c)
    (Eventually.of_forall fun S => bd _ (truncate_smooth i f S).continuous)

theorem with_potentials (r : ReferenceStack i o l μ p q U V D) (u : WallBuffer o K W)
    (a : Frame i X Y) (b : Frame o A B)
    (base : SmoothBound i o (W \ core o.R o.z) X Y A B m n H)
    (cj : Continuous J) (cl : Continuous L)
    (bj : ∀ w : Label, Continuous w → -(m * weightedRow i w w) ≤ Load.potential J w)
    (bl : ∀ w : Label, Continuous w → -(n * weightedRow o w w) ≤ Load.potential L w)
    (h : Square f) (k : Square g)
    (load : PulledLoads i o (W \ core o.R o.z) X Y A B f g E) :
    E/2 + weightedRow i f f + weightedRow o g g ≤ E + Load.potential J f + Load.potential L g ∧
      i.loadHalf f + o.loadHalf g ≤ H*E ∧ Half i f ∧ Half o g := by
  obtain ⟨bound,rest⟩ := extend r u a b base h k load
  refine ⟨?_,rest⟩
  linarith only [bound,potential_bound h cj bj,potential_bound k cl bl]

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
