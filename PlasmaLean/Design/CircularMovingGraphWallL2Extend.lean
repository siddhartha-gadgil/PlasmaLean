/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Collars

/-! # Sharp weak estimates on all square-integrable heights -/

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
variable {m n H : ℝ}

/-- The two quantitative estimates restricted to regular heights. -/
def SmoothBound (i o : CurvedFace) (D : Set Space) (X Y A B : Map3) (m n H : ℝ) : Prop :=
  ∀ {f g : Label} {E : ℝ}, ContDiff ℝ 1 f → Periodic f → ContDiff ℝ 1 g → Periodic g →
    PulledLoads i o D X Y A B f g E →
    (1+m)*weightedRow i f f + (1+n)*weightedRow o g g ≤ E/2 ∧ i.loadHalf f + o.loadHalf g ≤ H*E

/-- No loss of the two constants. The half-order conclusions assert
summability, so the second inequality is an estimate of a finite series value. -/
theorem extend_on (geo : Collars i o D) (a : Frame i X Y) (b : Frame o A B)
    (base : SmoothBound i o D X Y A B m n H)
    (h : Square f) (k : Square g) (load : PulledLoads i o D X Y A B f g E) :
    (1+m)*weightedRow i f f + (1+n)*weightedRow o g g ≤ E/2 ∧
      i.loadHalf f + o.loadHalf g ≤ H*E ∧ Half i f ∧ Half o g := by
  obtain ⟨p₁,p₂,E',lim,tests⟩ := recovery geo a b h k load
  have each (S : Finset FaceMode) := base (truncate_smooth i f S) (truncate_periodic i f S)
    (truncate_smooth o g S) (truncate_periodic o g S) (tests S)
  exact ⟨le_of_tendsto_of_tendsto (((row_tendsto i h).const_mul (1+m)).add
          ((row_tendsto o k).const_mul (1+n))) (lim.div_const 2)
          (Eventually.of_forall fun S => (each S).1),
    le_of_tendsto_of_tendsto ((cost_tendsto p₁).add (cost_tendsto p₂)) (lim.const_mul H)
      (Eventually.of_forall fun S => (each S).2),p₁,p₂⟩

/-- The reference-domain form for a fixed vessel. -/
theorem extend (r : ReferenceStack i o l μ p q U V D) (u : WallBuffer o K W)
    (a : Frame i X Y) (b : Frame o A B)
    (base : SmoothBound i o (W \ core o.R o.z) X Y A B m n H)
    (h : Square f) (k : Square g)
    (load : PulledLoads i o (W \ core o.R o.z) X Y A B f g E) :
    (1+m)*weightedRow i f f + (1+n)*weightedRow o g g ≤ E/2 ∧
      i.loadHalf f + o.loadHalf g ≤ H*E ∧ Half i f ∧ Half o g :=
  extend_on (collars r u) a b base h k load

theorem of_stable {M : CurvedFace → ℝ → ℝ} {δ : ℝ}
    (r : ReferenceStack i o l μ p q U V D) (u : WallBuffer o K W)
    (a : Frame i X Y) (b : Frame o A B) (s : StableLoads M i o l W δ H)
    (small : CurvedFace.SmallTraces i o l X Y A B δ)
    (h : Square f) (k : Square g)
    (load : PulledLoads i o (W \ core o.R o.z) X Y A B f g E) :
    (1+M i l)*weightedRow i f f + (1+M o l)*weightedRow o g g ≤ E/2 ∧
      i.loadHalf f + o.loadHalf g ≤ H*E ∧ Half i f ∧ Half o g :=
  extend r u a b (fun cf pf cg pg => s small cf pf cg pg) h k load

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
