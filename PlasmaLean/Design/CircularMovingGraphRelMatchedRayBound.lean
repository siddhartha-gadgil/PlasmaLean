/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayCylinder

/-! # Uniform coefficient bounds on the endpoint supports -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


/-- A common constant for the matrix kernel and its two partial
derivatives. The compact set K can be chosen independently of thickness. -/
structure KernelBound (ψ : Space → ℝ) (K : Set Space) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bounds : ∀ v : Space, ‖v‖ ≤ 1 → ∀ b ∈ tsupport ψ, ∀ y ∈ K,
    ‖operator ψ v b y‖ ≤ C ∧
    ‖fderiv ℝ (fun x => operator ψ v x y) b‖ ≤ C ∧
    ‖fderiv ℝ (operator ψ v b) y‖ ≤ C

variable {ψ : Space → ℝ} {K : Set Space} {C : ℝ}

theorem smooth_bdd {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} {g : E → F}
    (d : ContDiff ℝ ∞ g) (k : IsCompact s) :
    ∃ M : ℝ, ∀ x ∈ s, ‖g x‖ ≤ M :=
  k.exists_bound_of_continuousOn d.continuous.continuousOn

set_option maxHeartbeats 600000 in
theorem kernel_bound (a : Anchor ψ) (c : IsCompact K) :
    ∃ C, KernelBound ψ K C := by
  let T := closedBall (0:Space) 1 ×ˢ tsupport ψ ×ˢ K
  have k : IsCompact T := (isCompact_closedBall _ _).prod (a.compact.isCompact.prod c)
  let F := fun p : Space × Space × Space => operator ψ p.1 p.2.1 p.2.2
  have d : ContDiff ℝ ∞ F := operator_smooth a
  have s : ContDiff ℝ ∞ (Function.uncurry fun (p : Space × Space × Space) x =>
      operator ψ p.1 x p.2.2) :=
    d.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd.snd))
  have t : ContDiff ℝ ∞ (Function.uncurry fun (p : Space × Space × Space) x =>
      operator ψ p.1 p.2.1 x) :=
    d.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk contDiff_snd))
  have L : ContDiff ℝ ∞ (fun p : Space × Space × Space =>
      fderiv ℝ (fun x => operator ψ p.1 x p.2.2) p.2.1) :=
    s.fderiv contDiff_snd.fst (by simp)
  have R : ContDiff ℝ ∞ (fun p : Space × Space × Space =>
      fderiv ℝ (operator ψ p.1 p.2.1) p.2.2) :=
    t.fderiv contDiff_snd.snd (by simp)
  obtain ⟨u,w⟩ := smooth_bdd d k
  obtain ⟨l,g⟩ := smooth_bdd L k
  obtain ⟨r,q⟩ := smooth_bdd R k
  refine ⟨max 0 (max u (max l r)),le_max_left _ _,?_⟩
  intro v hv b hb y hy
  have m : (v,b,y) ∈ T := ⟨by simpa using hv,hb,hy⟩
  have a₀ : u ≤ max 0 (max u (max l r)) := (le_max_left _ _).trans (le_max_right _ _)
  have b₀ : max l r ≤ max 0 (max u (max l r)) := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨(w _ m).trans a₀,(g _ m).trans ((le_max_left _ _).trans b₀),
    (q _ m).trans ((le_max_right _ _).trans b₀)⟩

theorem operator_left (a : Anchor ψ) (v y : Space) :
    ContDiff ℝ ∞ (fun b => operator ψ v b y) := by
  have r : ContDiff ℝ ∞ (fun b : Space => (v,b,y)) := by fun_prop
  exact (operator_smooth a).comp r

theorem operator_right (a : Anchor ψ) (v b : Space) :
    ContDiff ℝ ∞ (operator ψ v b) := by
  have r : ContDiff ℝ ∞ (fun y : Space => (v,b,y)) := by fun_prop
  exact (operator_smooth a).comp r

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
