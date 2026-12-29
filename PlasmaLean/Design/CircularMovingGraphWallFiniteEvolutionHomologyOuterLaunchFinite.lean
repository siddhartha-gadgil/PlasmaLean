/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchProfile

/-! # Every finite-dimensional first-order exterior problem is solvable -/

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
variable {E : Submodule ℝ (Plane → ℝ)} {f₀ g₀ w : Plane → ℝ}
variable {d : ℝ × Space}


variable (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ)
    (k : ∀ y, 0 < ‖v.G (movedPoint Ψ o y)‖^2 + μ*q*γ)
    (c : ContDiff ℝ 2 Y) (a : IsOpen Ω) (h : frontier (core v.S v.w) ⊆ Ω)
include u pr ps pg k c a h

/-- Arbitrary test spaces, arbitrary requested linear defect, without
a smallness, rank or independence condition on the normal trace. -/
theorem prescribe_modes (s : E ≤ speeds Ψ o) [FiniteDimensional ℝ E]
    (L : Module.Dual ℝ E) :
    ∃ X, SameTrace v H Ω W μ p q ρ σ γ X Y ∧
      (fun z => fieldDiv X (movedPoint Ψ o z) - fieldDiv Y (movedPoint Ψ o z)) ∈ E ∧
      ∀ g, ∀ e : g ∈ E, surfaceRate Ψ o v.G X g (μ*q) γ =
        form u (trace Ψ o Y) g + L ⟨g,e⟩ := by
  obtain ⟨f,j,t⟩ := match_modes u k c s L
  obtain ⟨X,d,b,l⟩ := jet_profile u c
    ⟨speed_smooth u.reg (s j),speed_single (s j)⟩ a h pr ps pg
  refine ⟨X,d,?_,?_⟩
  · rwa [show (fun z => fieldDiv X (movedPoint Ψ o z) -
      fieldDiv Y (movedPoint Ψ o z)) = f from funext b]
  intro g e
  rw [l g (s e),t g e]
  ring

theorem finite_polarized (S : Set (Space → Space)) (f : S.Finite)
    (b : ∀ Z ∈ S, ContDiff ℝ 2 Z) :
    ∃ X, SameTrace v H Ω W μ p q ρ σ γ X Y ∧ Scalar u X γ ∧
      (fun z => fieldDiv X (movedPoint Ψ o z) - fieldDiv Y (movedPoint Ψ o z)) ∈
        Submodule.span ℝ (trace Ψ o '' insert Y S) ∧
      ∀ g ∈ Submodule.span ℝ (trace Ψ o '' insert Y S),
        form u (trace Ψ o X) g = surfaceRate Ψ o v.G X g (μ*q) γ := by
  let E := Submodule.span ℝ (trace Ψ o '' insert Y S)
  have s : E ≤ speeds Ψ o := by
    apply Submodule.span_le.mpr
    rintro _ ⟨Z,h,rfl⟩
    refine ⟨Z,?_,rfl⟩
    rcases h with rfl|h
    · exact c
    exact b _ h
  have : FiniteDimensional ℝ E :=
    FiniteDimensional.span_of_finite ℝ ((f.insert Y).image _)
  obtain ⟨X,d,j,p⟩ := prescribe_modes u pr ps pg k c a h s 0
  have r := trace_agrees u d.agrees
  have z (g : Plane → ℝ) (e : g ∈ E) :
      form u (trace Ψ o X) g = surfaceRate Ψ o v.G X g (μ*q) γ := by
    rw [r,p g e,LinearMap.zero_apply,add_zero]
  refine ⟨X,d,?_,j,z⟩
  intro T t
  have w : trace Ψ o X ∈ E := r.symm ▸ Submodule.subset_span
    (mem_image_of_mem _ (mem_insert _ _))
  rw [← z _ w,form_diagonal u d.smooth,cost_eq u (d.smooth.of_le (by norm_num)) t]

theorem finite_balanced (S : Set (Space → Space)) (f : S.Finite)
    (b : ∀ Z ∈ S, ContDiff ℝ 2 Z) :
    ∃ X, SameTrace v H Ω W μ p q ρ σ γ X Y ∧ Scalar u X γ ∧
      ∃ e : ContDiff ℝ 1 X, ∀ Z, ∀ j : Z ∈ S, EqOn Z 0 Wᶜ →
        vacuumRate (outer_side u) e ((b Z j).of_le (by norm_num)) =
          sheet Ψ o (tractionRate v.G X X (μ*q) γ) Z := by
  obtain ⟨X,d,p,_,w⟩ := finite_polarized u pr ps pg k c a h S f b
  have x : ContDiff ℝ 1 X := d.smooth.of_le (by norm_num)
  have r : tsupport X ⊆ W := fun _ hx => (d.support hx).1.2
  refine ⟨X,d,p,x,?_⟩
  intro Z j e
  have t := w (trace Ψ o Z) (Submodule.subset_span (mem_image_of_mem _ (mem_insert_of_mem _ j)))
  rw [← form_eq u d.smooth (b Z j) (wall_zero r) e,reduced_eq u _ _ γ,
    ← traction_response u x x (b Z j).continuous] at t
  exact sub_left_injective t

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
