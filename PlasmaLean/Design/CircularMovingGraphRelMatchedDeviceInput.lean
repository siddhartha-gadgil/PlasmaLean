/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedJumpExtensions

/-! # All physical input clauses except the stress correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical
namespace Mollifier
variable {τ β : ℝ} {v : Device τ β} {r R M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}

def Gaps.input (J : Gaps u) (S : Space → Space →ₗ[ℝ] Space) : Input :=
  ⟨inside v,outsideRegion v,sheets v,u.weight,J.F,J.G,S⟩

/-- The pressure at reference length one is measured in kinetic units. -/
def Gaps.pressure (J : Gaps u) (r : ℝ) := trial r (inside v) (outsideRegion v) 32 28.8 J.F J.G

structure Correction (J : Gaps u) (r M : ℝ) (S : Space → Space →ₗ[ℝ] Space) : Prop where
  smooth : ∀ v, ContDiff ℝ ∞ (fun x => S x v)
  symmetric : ∀ x v w, ⟪S x v,w⟫ = ⟪v,S x w⟫
  bound : ∀ x v, |⟪S x v,v⟫| ≤ M * r * J.pressure r x * ‖v‖^2

theorem Correction.zero (J : Gaps u) {r M : ℝ} (p : 0 ≤ r) (m : 0 ≤ M) :
    Correction J r M 0 := by
  refine ⟨fun _ => contDiff_const,fun _ _ _ => by simp,?_⟩
  intro x w
  have h : 0 ≤ J.pressure r x := by
    rcases p.eq_or_lt with e|e
    · simp [← e,Gaps.pressure,trial,transition,fraction,mass,average,density]
    obtain ⟨K,_,a⟩ := J.first.uniform
    obtain ⟨D,_,b⟩ := J.last.uniform
    have g := trial_bound (a:=32) (b:=28.8) v.v.dom.nested
      (a _ (le_max_left K D)) (b _ (le_max_right K D)) e x
    exact (mul_nonneg (by norm_num) (range e (outsideRegion v) x).1).trans g.1
  simp only [Pi.zero_apply,LinearMap.zero_apply,inner_zero_left,abs_zero]
  exact mul_nonneg (mul_nonneg (mul_nonneg m p) h) (sq_nonneg _)

theorem Gaps.valid (J : Gaps u) (K : ℝ) :
    ∃ R ε M : ℝ, 0 < R ∧ 0 < ε ∧ 0 < M ∧ ∀ r ∈ Ioc (0:ℝ) ε, ∀ S,
      Correction J r K S → Valid r R 1 32 28.8 M (J.input S) := by
  obtain ⟨R,o⟩ := u.last.rolling
  obtain ⟨ε,C,p,c,t⟩ := u.uniform
  obtain ⟨A,_,a⟩ := J.first.uniform
  obtain ⟨B,_,b⟩ := J.last.uniform
  let M := max C (max K (max A B))
  have ml : C ≤ M := le_max_left _ _
  have m := le_max_right C (max K (max A B))
  have i : A ≤ M := ((le_max_left A B).trans (le_max_right _ _)).trans m
  have j : B ≤ M := ((le_max_right A B).trans (le_max_right _ _)).trans m
  refine ⟨R,ε,M,o.positive,p,c.trans_le ml,?_⟩
  intro r h S s
  refine ⟨o,v.v.dom.nested,v.v.dom.oi.measurableSet,a M i,b M j,t r h M ml,
    s.smooth,s.symmetric,?_⟩
  intro x w
  have d := trial_bound (a:=32) (b:=28.8) v.v.dom.nested (a M i) (b M j) h.1 x
  have f : 0 ≤ J.pressure r x :=
    (mul_nonneg (by norm_num) (range h.1 (outsideRegion v) x).1).trans d.1
  rw [div_one]
  exact (s.bound x w).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans m) h.1.le) f) (sq_nonneg _))

theorem Gaps.physical_source (J : Gaps u) (S : Space → Space →ₗ[ℝ] Space) {w L : ℝ}
    (p : 0 < w) (l : 0 < L) (x : Space) :
    (((J.input S).dilate L).sources w 32 28.8).current x =
      fieldCurl (Traces.physical v w L) x :=
  (u.physical_curl p l x).symm

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
