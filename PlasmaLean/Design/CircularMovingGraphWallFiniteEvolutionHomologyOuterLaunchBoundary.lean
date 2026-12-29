/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchMixedRate

/-! # A smooth action on boundary vector fields -/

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


open scoped ShapeCoefficient

/-- This hypothesis concerns the action on vector labels as a whole.
It avoids differentiating individual C² labels in a high order norm. -/
def AngularAction (Ψ : Space ≃ₜ Space) (o : CurvedFace) (W : Set Space)
    (L : (Plane → Space) → ℝ) :=
  ∀ e : Plane, ∃ A : ℝ → ShapeCoefficient →L[ℝ] ℝ, ContDiffAt ℝ 12 A 0 ∧
    ∀ᶠ a in 𝓝 (0:ℝ), ∀ Z : Space → Space, ContDiff ℝ 2 Z → EqOn Z 0 Wᶜ →
      ∀ G : ShapeCoefficient, (∀ x, G x = fderiv ℝ Z x) →
        L (fun z => Z (movedPoint Ψ o (z+a • e))) = A a G

def equilibriumWork (u : WallData v H μ p q b i o U J D W Ψ C) (T : Plane → Space) :=
  ∫ z, staticDensity u z * ⟪T z,movedNormal Ψ o z⟫ ∂cellMeasure

def reaction (u : WallData v H μ p q b i o U J D W Ψ C) (V : Space → Space)
    (T : Plane → Space) :=
  form u (trace Ψ o V) (fun z => ⟪T z,movedNormal Ψ o z⟫) +
  ∫ z, movedArea Ψ o z * ⟪tractionRate v.G 0 V (μ*q) 2 (movedPoint Ψ o z) (T z),
      movedNormal Ψ o z⟫ ∂cellMeasure

include u

theorem reaction_eq (c : ContDiff ℝ 2 V) (s : EqOn V 0 Wᶜ)
    (z : ContDiff ℝ 2 Z) (d : EqOn Z 0 Wᶜ) :
    reaction u V (Z ∘ movedPoint Ψ o) =
      vacuumRate (outer_side u) (c.of_le (by norm_num)) (z.of_le (by norm_num)) := by
  have e := form_eq u c z s d
  rw [reduced,sheet,Outer.Affine.flux_rate u.reg] at e
  exact (sub_eq_iff_eq_add.mp e).symm

theorem equilibrium_action : AngularAction Ψ o W (equilibriumWork u) := by
  intro e
  obtain ⟨R,a,_⟩ := smooth_clock u.wall.cp (V:=0) contDiff_const (fun _ _ => rfl)
  obtain ⟨Q,l⟩ := angular u e
  obtain ⟨F,_,c,_,k⟩ := mixed_rate u a l
  refine ⟨F,c,?_⟩
  filter_upwards [k] with t ht Z z d G g
  rw [(ht Z z d G g).1,equilibriumWork]
  simp only [trace,Function.comp_apply,l.labels]

theorem reaction_action (c : ContDiff ℝ 14 V) (s : EqOn V 0 Wᶜ) :
    AngularAction Ψ o W (reaction u V) := by
  intro e
  obtain ⟨R,a,rfl⟩ := smooth_clock u.wall.cp c s
  obtain ⟨Q,l⟩ := angular u e
  obtain ⟨_,A,_,j,k⟩ := mixed_rate u a l
  refine ⟨A,j,?_⟩
  filter_upwards [k] with t ht Z z d G g
  obtain ⟨w,f⟩ := l.toSmoothClock.compose_test z d t
  rw [(ht Z z d G g).2,← reaction_eq u (c.of_le (by norm_num)) s w f]
  congr 1
  funext y
  simp only [Function.comp_apply,l.labels]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
