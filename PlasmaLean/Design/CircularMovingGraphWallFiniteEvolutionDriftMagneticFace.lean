/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftTwoBalls

/-! # Support planes and a uniform field bound on the inner sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

namespace Drift


/-- A supporting point of the enclosed core for each nonzero direction,
with a magnetic trace perpendicular to that direction. -/
def Supports (D E : Set Space) (B : Space → Space) (β : ℝ) : Prop :=
  ∀ c : Space, c ≠ 0 → ∃ x ∈ closure D, x ∈ E \ D ∧
    IsMaxOn (fun y => ⟪c,y⟫) (closure D) x ∧ ⟪c,B x⟫ = 0 ∧ β ≤ ‖B x‖

include u

theorem trace_lower (pm : 0 < μ) (pq : q < p) (z : Plane) :
    √(2*μ*(p-q)) ≤ ‖v.G (torusMap v.R v.z z)‖ := by
  obtain ⟨pl,_,_,a,_⟩ := u.pressure
  have e : (l^2) * (‖M z‖^2 - ‖A z‖^2) = 2*μ*(p-q) := by
    rw [a]
    field_simp
  have r := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) pm) (sub_pos.mpr pq)
  rw [v.trace₂]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Real.sq_sqrt r.le,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  nlinarith only [e,sq_nonneg (l*‖A z‖)]

/-- Tangency and the positive pressure jump alone yield a quantitative
lower bound at every support point. -/
theorem supporting (pm : 0 < μ) (pq : q < p) :
    Supports (core v.R v.z) (core v.S v.w) v.G (√(2*μ*(p-q))) := by
  intro c hc
  let f := innerSL ℝ c
  obtain ⟨x,hx,m⟩ := v.dom.ci.exists_isMaxOn ⟨_,subset_closure u.pressure.2.1⟩
    f.continuous.continuousOn
  have n : x ∉ core v.R v.z := by
    intro y
    have g := m.isLocalMax (mem_of_superset (v.dom.oi.mem_nhds y) subset_closure)
    have w : f = 0 := g.hasFDerivAt_eq_zero f.hasFDerivAt
    exact (real_inner_self_pos.mpr hc).ne' (congrArg (fun L : Space →L[ℝ] ℝ => L c) w)
  have j : x ∈ range (torusMap v.R v.z) := by
    rw [Faces.first u, v.dom.oi.frontier_eq]
    exact ⟨hx,n⟩
  refine ⟨x,hx,⟨v.nested hx,n⟩,m,?_⟩
  obtain ⟨z,rfl⟩ := j
  have a : IsMaxOn (f ∘ torusMap v.R v.z) univ z := by
    intro y _
    exact m (frontier_subset_closure ((Faces.first u).subset (mem_range_self y)))
  have d := (v.dom.inner.contDiff_torusMap.differentiable (by norm_num) z).hasFDerivAt
  have r := (a.isLocalMax univ_mem).hasFDerivAt_eq_zero (f.hasFDerivAt.comp z d)
  obtain ⟨w,e⟩ := v.tangent₂ z
  refine ⟨?_,trace_lower u pm pq z⟩
  rw [v.trace₂,← e]
  exact congrArg (fun L : Plane →L[ℝ] ℝ => L w) r

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
