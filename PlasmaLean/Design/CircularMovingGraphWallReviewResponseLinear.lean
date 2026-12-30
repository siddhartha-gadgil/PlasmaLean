/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewResponseBound
public import PlasmaLean.Design.CircularMovingGraphWallReviewResponseSpace

/-! # Linear half-order extension of the vacuum response -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

namespace Response

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

def selected (g : heights o) : ShellL2 (Exterior v W) :=
  ((bounded u).choose_spec.2 g.1 g.2).choose

theorem selected_least (g : heights o) : WallResponse v H W g.1 (selected u g) :=
  ((bounded u).choose_spec.2 g.1 g.2).choose_spec.1

theorem pair (g : heights o) (Z : Space → Space)
    (c : ClosedTest (closure (Exterior v W)) Z) (m : MemLp Z 2 (volume.restrict (Exterior v W))) :
    ⟪selected u g,m.toLp Z⟫ = -⟪surface (kernel_cont u c),g.1⟫ := by
  rw [shell_inner,(selected_least u g).1.2 _ c]
  exact congrArg Neg.neg (face_pair u c (g := g.1) (EventuallyEq.refl _ _))

theorem vanishes (g : heights o) (z : ShellL2 (Exterior v W))
    (p : WallVacuum.Invisible (Exterior v W) z) : ⟪selected u g,z⟫ = 0 :=
  least_orthogonal (compact u) (selected_least u g) p

theorem separate {x : ShellL2 D} (cp : IsCompact (closure D))
    (z : ∀ Z, ClosedTest (closure D) Z → ∀ m : MemLp Z 2 (volume.restrict D),
      ⟪x,m.toLp Z⟫ = 0)
    (p : ∀ y, WallVacuum.Invisible D y → ⟪x,y⟫ = 0) : x = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  apply p x
  intro Z c
  have m := (c.mem cp).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  rw [← shell_inner x m]
  exact z _ c m

/-- The actual linear map on all half-order heights. The estimate uses the
half-order norm on this subspace, not the ambient surface L² norm. -/
def extension : heights o →ₗ[ℝ] ShellL2 (Exterior v W) where
  toFun := selected u
  map_add' f g := by
    apply sub_eq_zero.mp
    apply separate (compact u)
    · intro Z c m
      rw [inner_sub_left,inner_add_left,pair u _ Z c m,pair u _ Z c m,pair u _ Z c m,
        Submodule.coe_add,inner_add_right]
      ring
    intro z hz
    rw [inner_sub_left,inner_add_left,vanishes u _ z hz,vanishes u _ z hz,vanishes u _ z hz]
    ring
  map_smul' a f := by
    apply sub_eq_zero.mp
    apply separate (compact u)
    · intro Z c m
      rw [inner_sub_left,real_inner_smul_left,pair u _ Z c m,pair u _ Z c m,
        Submodule.coe_smul_of_tower,real_inner_smul_right,RingHom.id_apply]
      ring
    intro z hz
    rw [inner_sub_left,real_inner_smul_left,vanishes u _ z hz,vanishes u _ z hz]
    ring

end Response
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
