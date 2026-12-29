/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSeparation

/-! # Obstructions invisible to every prescribed finite test family -/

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

theorem omit_mode (s : E ≤ speeds Ψ o) [FiniteDimensional ℝ E] :
    ∃ X, SameTrace v H Ω W μ p q ρ σ γ X Y ∧
      (∀ g ∈ E, form u (trace Ψ o X) g = surfaceRate Ψ o v.G X g (μ*q) γ) ∧
      ¬ Polarized u X γ := by
  obtain ⟨g,b,n⟩ := missing_speed u E
  obtain ⟨L,j,t⟩ := Submodule.exists_le_ker_of_notMem n
  let F := E ⊔ Submodule.span ℝ {g}
  have e : E ≤ F := le_sup_left
  have z : g ∈ F := (show Submodule.span ℝ {g} ≤ F from le_sup_right)
    (Submodule.subset_span (mem_singleton _))
  have d : F ≤ speeds Ψ o := sup_le s (Submodule.span_le.mpr (singleton_subset_iff.mpr b))
  have : FiniteDimensional ℝ F := by unfold F; infer_instance
  obtain ⟨X,q₀,_,w⟩ := prescribe_modes u pr ps pg k c a h d (L.comp F.subtype)
  have r := trace_agrees u q₀.agrees
  refine ⟨X,q₀,?_,?_⟩
  · intro y hy
    have m : L y = 0 := t hy
    rw [r,w y (e hy),LinearMap.comp_apply,Submodule.subtype_apply,m,add_zero]
  intro l
  obtain ⟨Z,f,i⟩ := speed_lift b
  have v := l Z f
  rw [r,i,w g z,LinearMap.comp_apply,Submodule.subtype_apply] at v
  exact j (by linarith only [v])

/-- A prescribed finite family may be tested together with the exact
diagonal equation and all scalar inequalities. They still cannot detect
whether even the first derivative of exterior balance holds. -/
theorem finite_obstruction (pm : 0 < μ) (pq : q ≤ p)
    (S : Set (Space → Space)) (f : S.Finite) (b : ∀ Z ∈ S, ContDiff ℝ 2 Z) :
    ∃ X, SameTrace v H Ω W μ p q ρ σ γ X Y ∧ Scalar u X γ ∧
      (∀ V, ContDiff ℝ 2 V → trace Ψ o V = trace Ψ o Y →
        budget Ψ o V ≤ response Ψ o v X V μ p q γ) ∧
      (∃ e : ContDiff ℝ 1 X, ∀ Z, ∀ j : Z ∈ S, EqOn Z 0 Wᶜ →
        vacuumRate (outer_side u) e ((b Z j).of_le (by norm_num)) =
          sheet Ψ o (tractionRate v.G X X (μ*q) γ) Z) ∧
      ¬ Polarized u X γ ∧
      ∀ m I, Solution v H W μ p q ρ σ γ m I → IsPreconnected I → 0 ∈ I → I.Nontrivial →
        EqOn (Material.velocity m.shell 0) X (range (Forms.torusMap v.S v.w)) →
        ¬ EqOn (fieldDiv (Material.velocity m.shell 0)) (fieldDiv X)
          (range (Forms.torusMap v.S v.w)) := by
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
  obtain ⟨X,d,w,n⟩ := omit_mode u pr ps pg k c a h s
  have r := trace_agrees u d.agrees
  have x : ContDiff ℝ 1 X := d.smooth.of_le (by norm_num)
  have l : tsupport X ⊆ W := fun _ hx => (d.support hx).1.2
  have e : Scalar u X γ := by
    intro T t
    have j : trace Ψ o X ∈ E := r.symm ▸ Submodule.subset_span
      (mem_image_of_mem _ (mem_insert _ _))
    rw [← w _ j,form_diagonal u d.smooth,cost_eq u x t]
  refine ⟨X,d,e,?_,⟨x,?_⟩,n,fun _ _ q hn z m a b =>
    n (polarized_jet u q hn z m d.smooth a b)⟩
  · intro V g h
    obtain ⟨T,t⟩ := (u.stable _ _ _ _ (plasma_test x i o Ψ)).1.exists
    have j := response_floor u pm pq x g
      (show WallResponse v H W (trace Ψ o V) T from (h.trans r.symm).symm ▸ t) γ
    rwa [h.trans r.symm,e T t,add_sub_cancel_right] at j
  intro Z j y
  have t := w (trace Ψ o Z) (Submodule.subset_span (mem_image_of_mem _ (mem_insert_of_mem _ j)))
  rw [← form_eq u d.smooth (b Z j) (wall_zero l) y,reduced_eq u _ _ γ,
    ← traction_response u x x (b Z j).continuous] at t
  exact sub_left_injective t

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
