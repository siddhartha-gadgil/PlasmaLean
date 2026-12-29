/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchVector

/-! # Regularity of the reference pressure and normal vacuum response -/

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
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}


def normalTest (Ψ : Space ≃ₜ Space) (o : CurvedFace) (h : Plane → ℝ) (z : Plane) :=
  h z • movedNormal Ψ o z

theorem tested_normal (r : RegularMove Ψ) (o : CurvedFace) (h : Plane → ℝ) (z : Plane) :
    ⟪normalTest Ψ o h z,movedNormal Ψ o z⟫ = h z := by
  rw [normalTest,real_inner_smul_left,real_inner_self_eq_norm_sq,r.normal_unit,one_pow,mul_one]

theorem AngularAction.normal_density {L : (Plane → Space) → ℝ} (l : AngularAction Ψ o W L)
    (r : RegularMove Ψ) (p : IsOpen W) (b : range (movedPoint Ψ o) ⊆ W) :
    ∃ f : Plane → ℝ, FaceRegular o 5 f ∧
      ∀ h ∈ speeds Ψ o, L (normalTest Ψ o h) = ∫ z, f z * h z ∂cellMeasure := by
  obtain ⟨f,c,d,k⟩ := l.vector_density r p b
  refine ⟨fun z => ⟪f z,movedNormal Ψ o z⟫,
    ⟨c.inner ℝ ((r.normal_smooth o).of_le (by norm_num)),?_⟩,?_⟩
  · intro y z e
    dsimp only
    rw [d _ _ e,movedNormal_descends Ψ o _ _ e]
  intro h a
  have t : ContDiff ℝ 2 (normalTest Ψ o h) :=
    (speed_smooth r a).smul ((r.normal_smooth o).of_le (by norm_num))
  have m (y z : Plane) (e : o.toTestFace.map y = o.toTestFace.map z) :
      normalTest Ψ o h y = normalTest Ψ o h z := by
    rw [normalTest,normalTest,speed_single a _ _ e,movedNormal_descends Ψ o _ _ e]
  rw [k _ t m]
  apply integral_congr_ae
  filter_upwards with z
  rw [normalTest,real_inner_smul_right,mul_comm]

include u

theorem moved_inside : range (movedPoint Ψ o) ⊆ W := by
  rw [u.last,Faces.last u]
  exact frontier_subset_closure.trans u.gap

/-- The scalar magnetic pressure on the moving face inherits five
angular derivatives without a matching hypothesis on the ambient jet. -/
theorem static_regular : FaceRegular o 5 (staticDensity u) := by
  obtain ⟨f,c,h⟩ := (equilibrium_action u).normal_density u.reg u.wall.op (moved_inside u)
  have p : Periodic (staticDensity u) := by
    apply periodic_face o
    intro y z e
    dsimp only [staticDensity,movedPoint]
    rw [e,movedArea_descends Ψ o _ _ e]
  have r : staticDensity u = f := by
    apply representation_unique (static_continuous u) p c.1.continuous (periodic_face o c.2)
    intro t d i
    rw [← h t (face_speed u.reg ⟨d,o.descends i.first i.second⟩),equilibriumWork]
    simp only [tested_normal u.reg]
  exact r.symm ▸ c

theorem weight_five (γ : ℝ) : FaceRegular o 5 (strainWeight u γ) := by
  refine ⟨?_,(weight_regular u γ).2⟩
  have d : strainWeight u γ = fun z =>
      -2 * staticDensity u z + movedArea Ψ o z * (μ*q*(γ-2)) := by
    funext z
    rw [strainWeight,staticDensity]
    ring
  rw [d]
  exact (contDiff_const.mul (static_regular u).1).add
    (((u.reg.area_smooth o).of_le (by norm_num)).mul contDiff_const)

theorem reaction_five (c : ContDiff ℝ 14 V) (s : EqOn V 0 Wᶜ) :
    ∃ f : Plane → ℝ, FaceRegular o 5 f ∧
      ∀ h ∈ speeds Ψ o, reaction u V (normalTest Ψ o h) = ∫ z, f z * h z ∂cellMeasure :=
  (reaction_action u c s).normal_density u.reg u.wall.op (moved_inside u)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
