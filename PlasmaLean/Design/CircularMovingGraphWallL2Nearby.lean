/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Area

/-! # A fixed-vessel neighbourhood theorem for all physical flux variations -/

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

def AtFlux (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (X Y Z : Space → Space)
    (W : Set Space) (C : ℝ) : Prop :=
  ∀ {f g : Label} {F G J : Space → Space},
    SurfaceL2 (movedPoint Ψ i) f → SurfaceL2 (movedPoint Ψ o) g →
    Flux (movedPoint Ψ i) (movedPoint Ψ o) X Y Z
      (Ψ '' core i.R i.z) (Ψ '' core o.R o.z) W f g F G J →
    Gap i o Ψ X Y Z f g C (magnetic (Ψ '' core i.R i.z) (Ψ '' core o.R o.z) W F G J)

theorem AtTests.flux (h : AtTests i o Ψ X Y Z W C)
    (r : ReferenceStack i o l μ p q U V D) (u : WallBuffer o K W)
    (c : ContDiff ℝ 2 Ψ) (iv : ∀ x, (fderiv ℝ Ψ x).IsInvertible) :
    AtFlux i o Ψ X Y Z W C := by
  have ci : IsCompact (closure (Ψ '' core i.R i.z)) := by
    rw [← Ψ.image_closure]
    exact r.dom.ci.image Ψ.continuous
  have co : IsCompact (closure (Ψ '' core o.R o.z)) := by
    rw [← Ψ.image_closure]
    exact r.dom.co.image Ψ.continuous
  intro f g F G J hf hg t
  exact h ((area_equiv i c iv).mp hf) ((area_equiv o c iv).mp hg) (t.tests ci co u.cp)

/-- The wall and both constants are fixed before choosing the two
perturbed surfaces, their four magnetic traces and the L² heights.
No smoothness assumption is imposed on the volume variations. -/
theorem nearby (r : ReferenceStack i o l μ p q U V D) (u : WallBuffer o K W)
    (s : StableLoads M i o l W δ C) (pd : 0 < δ) (pl : 0 < l)
    (fi : FaceBound i l (M i l) i.toTestFace.map (i.X ∘ i.toTestFace.map) (i.Y ∘ i.toTestFace.map))
    (fo : FaceBound o l (M o l) o.toTestFace.map (o.X ∘ o.toTestFace.map) (o.Y ∘ o.toTestFace.map)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (Ψ : Space ≃ₜ Space) (X Y Z : Space → Space),
      Move Ψ W ε → NearbyFace i l Ψ ε X Y → NearbyFace o l Ψ ε Y Z →
      AtTests i o Ψ X Y Z W C ∧ AtFlux i o Ψ X Y Z W C := by
  obtain ⟨ε,⟨d,t⟩,pe⟩ := ((distortion.and (near_tests r u s pd pl fi fo)).and
    self_mem_nhdsWithin).exists
  refine ⟨ε,pe,?_⟩
  intro Ψ X Y Z m a b
  have h : AtTests i o Ψ X Y Z W C := t Ψ X Y Z m a b
  exact ⟨h,h.flux r u m.smooth (d Ψ W m).1⟩

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
