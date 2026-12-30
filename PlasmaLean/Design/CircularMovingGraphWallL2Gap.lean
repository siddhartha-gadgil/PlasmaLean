/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Control

/-! # The two-interface gap at all nearby physical traces -/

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

variable {i o : CurvedFace} {X Y Z : Space → Space} {Ψ : Space ≃ₜ Space}
    {K U V D W : Set Space} {l μ p q δ C E ε : ℝ} {f g : Label}
    {M : CurvedFace → ℝ → ℝ}

def Gap (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (X Y Z : Space → Space)
    (f g : Label) (C E : ℝ) : Prop :=
  E/2 + weightedRow i f f + weightedRow o g g ≤ E +
      Load.potential (normalCost i Ψ X Y) f + Load.potential (normalCost o Ψ Y Z) g ∧
    i.loadHalf f + o.loadHalf g ≤ C*E ∧ Half i f ∧ Half o g

/-- A uniform statement in physical coordinates with the Cauchy bounds
on closed one-forms as its weak flux hypothesis. -/
def AtTests (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (X Y Z : Space → Space)
    (W : Set Space) (C : ℝ) : Prop :=
  ∀ {f g : Label} {E : ℝ}, Square f → Square g →
    WallTests (movedPoint Ψ i) (movedPoint Ψ o) X Y Z
      (Ψ '' core i.R i.z) (Ψ '' core o.R o.z) W f g E → Gap i o Ψ X Y Z f g C E

theorem atTests (r : ReferenceStack i o l μ p q U V D) (u : WallBuffer o K W)
    (s : StableLoads M i o l W δ C) (pd : 0 < δ)
    (m : Move Ψ W ε) (iv : ∀ x, (fderiv ℝ Ψ x).IsInvertible)
    (dist : ∀ x, |(fderiv ℝ Ψ x).det| * ‖(fderiv ℝ Ψ x).inverse‖^2 ≤ 2)
    (a : Controlled i l (M i l) (δ/2) Ψ X Y)
    (b : Controlled o l (M o l) (δ/2) Ψ Y Z) : AtTests i o Ψ X Y Z W C := by
  intro f g E h k load
  have st : WallL2.SmallTraces i o l (pullDensity i Ψ X) (pullDensity i Ψ Y)
      (pullDensity o Ψ Y) (pullDensity o Ψ Z) (δ/2) := ⟨a.a,a.b,b.a,b.b⟩
  exact with_potentials r u a.basis b.basis
    (fun cf pf cg pg => stable s r u pd st cf pf cg pg)
    a.cont b.cont a.bound b.bound h k
    (pull load r u m.smooth iv dist rfl rfl rfl rfl m.image)

theorem near_tests (r : ReferenceStack i o l μ p q U V D) (u : WallBuffer o K W)
    (s : StableLoads M i o l W δ C) (pd : 0 < δ) (pl : 0 < l)
    (fi : FaceBound i l (M i l) i.toTestFace.map (i.X ∘ i.toTestFace.map) (i.Y ∘ i.toTestFace.map))
    (fo : FaceBound o l (M o l) o.toTestFace.map (o.X ∘ o.toTestFace.map) (o.Y ∘ o.toTestFace.map)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (Ψ : Space ≃ₜ Space) (X Y Z : Space → Space),
      Move Ψ W ε → NearbyFace i l Ψ ε X Y → NearbyFace o l Ψ ε Y Z →
      AtTests i o Ψ X Y Z W C := by
  filter_upwards [distortion,control pl (half_pos pd) fi,control pl (half_pos pd) fo]
    with ε d a b Ψ X Y Z m x y
  exact atTests r u s pd m (d Ψ W m).1 (d Ψ W m).2
    (a Ψ W X Y m x) (b Ψ W Y Z m y)

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
