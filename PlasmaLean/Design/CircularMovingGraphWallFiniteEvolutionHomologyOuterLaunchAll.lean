/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchVacuumCost

/-! # All lift inequalities can be met simultaneously at prescribed outer velocity -/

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


include u

theorem compact_lift (c : ContDiff ℝ 2 V) (X : Space → Space) (γ : ℝ) :
    ∃ Z, ContDiff ℝ 2 Z ∧ HasCompactSupport Z ∧ trace Ψ o Z = trace Ψ o V ∧
      response Ψ o v X Z μ p q γ = response Ψ o v X V μ p q γ := by
  obtain ⟨φ,k,r,_,a⟩ := Drift.cutoff_exists v.dom.co u.wall.op u.gap
  let Z := φ • V
  have e (x) (hx : x ∈ closure (core v.S v.w)) : Z =ᶠ[𝓝 x] V := by
    filter_upwards [a x hx] with y hy
    change φ y • V y = V y
    rw [hy,one_smul]
  have f (x) (hx : x ∈ range (movedPoint Ψ o)) : Z =ᶠ[𝓝 x] V := by
    rw [u.last] at hx
    exact e _ (frontier_subset_closure ((Faces.last u).subset hx))
  refine ⟨Z,(k.of_le (by norm_num)).smul c,r.smul_right,?_,?_⟩
  · funext y
    rw [trace,trace,(f _ (mem_range_self y)).self_of_nhds]
  rw [response,response,volume_eq (inner_side v)
      (X:=V) (fun _ hx => (e _ (subset_closure (v.nested (subset_closure hx)))).fderiv_eq),
    volume_eq (middle_side u) (X:=V) (fun _ hx => (e _ (subset_closure hx.1)).fderiv_eq)]
  congr 1
  apply flux_eq u.reg
  intro x hx
  dsimp only [loadRate,pressureRate,fieldDiv]
  rw [(f x hx).self_of_nhds,(f x hx).fderiv_eq]

theorem response_floor (pm : 0 < μ) (pq : q ≤ p) (b : ContDiff ℝ 1 X)
    (c : ContDiff ℝ 2 V)
    {T : ShellL2 (W \ core v.S v.w)} (d : WallResponse v H W (trace Ψ o V) T)
    (γ : ℝ) :
    budget Ψ o V + surfaceRate Ψ o v.G X (trace Ψ o V) (μ*q) γ -
      vacuumCost Ψ o v H W (trace Ψ o V) T ≤ response Ψ o v X V μ p q γ := by
  obtain ⟨Z,e,k,h,a⟩ := compact_lift u c X γ
  have g : WallResponse v H W (trace Ψ o Z) T := h.symm ▸ d
  have r := response_floor_compact u pm pq b e k g γ
  rwa [a,budget,h] at r

/-- Every nonzero normal velocity of positive budget admits a single
launch satisfying all the scalar tests at once, even with arbitrary
strict margin. No continuation is asserted. -/
theorem all_tests (pm : 0 < μ) (pq : q ≤ p) (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ)
    (k : ∀ y, 0 < ‖v.G (movedPoint Ψ o y)‖^2 + μ*q*γ)
    (c : ContDiff ℝ 2 Y) (n : 0 < budget Ψ o Y)
    (a : IsOpen Ω) (h : frontier (core v.S v.w) ⊆ Ω) (r : ℝ) :
    ∃ X, SameTrace v H Ω W μ p q ρ σ γ X Y ∧
      ∀ V, ContDiff ℝ 2 V → trace Ψ o V = trace Ψ o Y →
        budget Ψ o V + r < response Ψ o v X V μ p q γ := by
  have y : ContDiff ℝ 1 Y := c.of_le (by norm_num)
  obtain ⟨T,d⟩ := (u.stable _ _ _ _ (plasma_test y i o Ψ)).1.exists
  let B := surfaceRate Ψ o v.G Y (trace Ψ o Y) (μ*q) γ - vacuumCost Ψ o v H W (trace Ψ o Y) T
  obtain ⟨X,l,s⟩ := prescribe u pr ps pg k c n a h (r-B+1)
  refine ⟨X,l,?_⟩
  intro V e j
  have g : WallResponse v H W (trace Ψ o V) T := j.symm ▸ d
  have b := response_floor u pm pq y e g γ
  rw [j] at b
  rw [s _ (e.of_le (by norm_num)) j]
  dsimp only [B]
  linarith only [b]

theorem all_affine (pm : 0 < μ) (pq : q ≤ p) (p₀ : 0 < q)
    (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ) (nd : d ≠ 0)
    (a : IsOpen Ω) (h : frontier (core v.S v.w) ⊆ Ω) (r : ℝ) :
    ∃ X, SameTrace v H Ω W μ p q ρ σ γ X (Outer.Affine.change d) ∧
      ∀ V, ContDiff ℝ 2 V → trace Ψ o V = trace Ψ o (Outer.Affine.change d) →
        budget Ψ o V + r < response Ψ o v X V μ p q γ := by
  have x := zero_lt_one.trans pg
  exact all_tests u pm pq pr ps pg (fun _ => by positivity) (Outer.Affine.smooth d)
    (definite v.dom.outer u.reg u.last nd) a h r

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
