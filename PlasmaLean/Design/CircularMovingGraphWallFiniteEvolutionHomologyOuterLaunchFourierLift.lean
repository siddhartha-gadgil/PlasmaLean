/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFourierLiftControl

/-! # A bounded gradient lift for the angular pressure functional -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip




variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)

/-- The angular gradient lift can be supported in any prescribed open
neighborhood of the moved torus. -/
theorem angular_lift_on (o : CurvedFace) (c : RegularMove Ψ) (op : IsOpen W)
    (sub : range (movedPoint Ψ o) ⊆ W) (w : Space) :
    ∃ M : (Plane → ℝ) → ShapeCoefficient,
      (∃ K > (0:ℝ), ∀ h : Plane → ℝ, ContDiff ℝ 2 h → Periodic h →
        ∀ R : ℝ, 0 ≤ R → (∀ z, ‖h z‖ ≤ R ∧ ‖fderiv ℝ h z‖ ≤ R) → ‖M h‖ ≤ K*R) ∧
      ∀ h : Plane → ℝ, ContDiff ℝ 2 h → Periodic h →
        ∃ Z : Space → Space, ContDiff ℝ 2 Z ∧ EqOn Z 0 Wᶜ ∧
          (∀ z, Z (movedPoint Ψ o z) = h z • w) ∧ ∀ x, M h x = fderiv ℝ Z x := by
  classical
  obtain ⟨B,p,l⟩ := FourierTest.extensions o c op sub w
  have aux (h : Plane → ℝ) : ∃ D : ShapeCoefficient, ContDiff ℝ 2 h → Periodic h →
      (∀ R : ℝ, 0 ≤ R → (∀ z, ‖h z‖ ≤ R ∧ ‖fderiv ℝ h z‖ ≤ R) → ‖D‖ ≤ B*R) ∧
      ∃ Z : Space → Space, ContDiff ℝ 2 Z ∧ EqOn Z 0 Wᶜ ∧
        (∀ z, Z (movedPoint Ψ o z) = h z • w) ∧ ∀ x, D x = fderiv ℝ Z x := by
    by_cases ok : ContDiff ℝ 2 h ∧ Periodic h
    · obtain ⟨Z,g,k,e,t,b⟩ := l h ok.1 ok.2
      have d := g.continuous_fderiv (by norm_num)
      obtain ⟨L,u⟩ := (k.fderiv ℝ).exists_bound_of_continuous d
      refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ d L u,fun _ _ =>
        ⟨fun R r v => ?_,Z,g,e,t,fun _ => rfl⟩⟩
      exact BoundedContinuousFunction.norm_le_of_nonempty.mpr (b R r v)
    exact ⟨0,fun g t => (ok ⟨g,t⟩).elim⟩
  choose N hN using aux
  exact ⟨N,⟨B,p,fun h g t => (hN h g t).1⟩,fun h g t => (hN h g t).2⟩

include u in
theorem angular_lift (w : Space) :
    ∃ M : (Plane → ℝ) → ShapeCoefficient,
      (∃ K > (0:ℝ), ∀ h : Plane → ℝ, ContDiff ℝ 2 h → Periodic h →
        ∀ R : ℝ, 0 ≤ R → (∀ z, ‖h z‖ ≤ R ∧ ‖fderiv ℝ h z‖ ≤ R) → ‖M h‖ ≤ K*R) ∧
      ∀ h : Plane → ℝ, ContDiff ℝ 2 h → Periodic h →
        ∃ Z : Space → Space, ContDiff ℝ 2 Z ∧ EqOn Z 0 Wᶜ ∧
          (∀ z, Z (movedPoint Ψ o z) = h z • w) ∧ ∀ x, M h x = fderiv ℝ Z x := by
  apply angular_lift_on o u.reg u.wall.op _ w
  have ho : range o.toTestFace.map ⊆ closure (core o.R o.z) := by
    rw [o.closure_core_eq u.ref.oo]
    exact subset_union_right
  rintro _ ⟨z,rfl⟩
  exact u.keep ▸ mem_image_of_mem Ψ (u.wall.gap (ho (mem_range_self z)))

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
