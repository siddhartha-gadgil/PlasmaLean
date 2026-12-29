/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFixed

/-! # The exterior response acts on normal trace data alone -/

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
variable {d : ℝ × Space}


theorem trace_zero (Ψ : Space ≃ₜ Space) (o : CurvedFace) :
    trace Ψ o 0 = 0 := by
  funext y
  simp [trace]

theorem trace_sub (Ψ : Space ≃ₜ Space) (o : CurvedFace) (X Z : Space → Space) :
    trace Ψ o (X-Z) = trace Ψ o X - trace Ψ o Z := by
  funext y
  rw [trace,Pi.sub_apply,inner_sub_left]
  rfl

include u

theorem reduced_congr (c : ContDiff ℝ 1 V) (a : ContDiff ℝ 1 X) (e : ContDiff ℝ 1 Z)
    (h : X = Z) : reduced u c a = reduced u c e := by subst Z; rfl

theorem reduced_sub (c : ContDiff ℝ 1 V) (a : ContDiff ℝ 1 X) (e : ContDiff ℝ 1 Z) :
    reduced u c (show ContDiff ℝ 1 (X-Z) from a.sub e) = reduced u c a - reduced u c e := by
  rw [eq_sub_iff_add_eq,← reduced_add u c (show ContDiff ℝ 1 (X-Z) from a.sub e) e]
  exact reduced_congr u _ _ _ (sub_add_cancel _ _)

theorem reduced_null (c : ContDiff ℝ 2 V) (s : EqOn V 0 Wᶜ) (e : ContDiff ℝ 1 Z)
    (k : HasCompactSupport V) (a : Balanced u 0 Z 2) :
    reduced u (c.of_le (by norm_num)) e = 0 := by
  obtain ⟨d,h⟩ := a
  rw [reduced_symm u _ _ k,reduced,sub_eq_zero]
  exact h V c s

theorem reduced_tangent (c : ContDiff ℝ 2 V) (s : EqOn V 0 Wᶜ)
    (e : ContDiff ℝ 2 Z) (r : EqOn Z 0 Wᶜ) (t : trace Ψ o Z = 0) :
    reduced u (c.of_le (by norm_num)) (e.of_le (by norm_num)) = 0 := by
  obtain ⟨φ,g,k,b,h⟩ := Drift.cutoff_exists v.dom.co u.wall.op u.gap
  let Y := φ • Z
  have a : ContDiff ℝ 2 Y := (g.of_le (by norm_num)).smul e
  have f : tsupport Y ⊆ W := (tsupport_smul_subset_left φ Z).trans b
  have j : EqOn Y Z (frontier (core v.S v.w)) := by
    intro x hx
    change φ x • Z x = Z x
    rw [(h _ (frontier_subset_closure hx)).self_of_nhds,one_smul]
  have l : trace Ψ o Y = trace Ψ o (Material.velocity rest.shell 0) := by
    rw [stationary_shell,trace_zero,← t]
    apply trace_agrees u
    rw [Faces.last u]
    exact j
  have w := Rest.solution u zero_lt_one zero_lt_one (by norm_num : (1:ℝ) < 2) univ
  have q₀ := balanced_lift u w isPreconnected_univ (mem_univ _) interval a k.smul_right f l
  rw [stationary_shell] at q₀
  have q₁ : Balanced u 0 (Z-Y) 2 := by
    refine balanced_fixed u (e.sub a) ?_ ?_
    · intro x hx
      rw [Pi.sub_apply,r hx,wall_zero f hx,sub_self]
      rfl
    intro x hx
    rw [Pi.sub_apply,j hx,sub_self]
    rfl
  have u₀ := reduced_null u c s (a.of_le (by norm_num)) (wall_compact u s) q₀
  have u₁ := reduced_null u c s (show ContDiff ℝ 1 (Z-Y) from
    (e.sub a).of_le (by norm_num)) (wall_compact u s) q₁
  rwa [reduced_sub u _ (e.of_le (by norm_num)) (a.of_le (by norm_num)),u₀,sub_zero] at u₁

/-- Arbitrary relabelings of the test, including those with support
touching the rigid wall, do not affect the reduced response. -/
theorem reduced_descends (c : ContDiff ℝ 2 V) (s : EqOn V 0 Wᶜ)
    (a : ContDiff ℝ 2 X) (h : EqOn X 0 Wᶜ) (e : ContDiff ℝ 2 Z) (r : EqOn Z 0 Wᶜ)
    (t : trace Ψ o X = trace Ψ o Z) :
    reduced u (c.of_le (by norm_num)) (a.of_le (by norm_num)) =
      reduced u (c.of_le (by norm_num)) (e.of_le (by norm_num)) := by
  rw [← sub_eq_zero,← reduced_sub]
  refine reduced_tangent u c s (show ContDiff ℝ 2 (X-Z) from a.sub e) ?_ ?_
  · intro x hx
    rw [Pi.sub_apply,h hx,r hx,sub_self]
    rfl
  rw [trace_sub,t,sub_self]

theorem balanced_iff (b : ContDiff ℝ 1 X) (c : ContDiff ℝ 1 V) :
    Balanced u X V γ ↔
      ∀ Z, ∀ e : ContDiff ℝ 2 Z, EqOn Z 0 Wᶜ →
        reduced u c (e.of_le (by norm_num)) =
          surfaceRate Ψ o v.G X (trace Ψ o Z) (μ*q) γ := by
  constructor
  · rintro ⟨_,h⟩ Z e s
    rw [reduced_eq u _ _ γ,h Z e s,traction_response u b c e.continuous]
  intro h
  refine ⟨c,?_⟩
  intro Z e s
  have f := h Z e s
  rw [reduced_eq u _ _ γ,← traction_response u b c e.continuous] at f
  linarith only [f]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
