/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMultiplier

/-! # Lifting estimates at the spatial gas boundary to phase space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Edge

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {Ω : Set E} {f : E → F} {g : E → G}

omit [NormedSpace ℝ E] in
theorem Region.phase (o : Region Ω) : Region (Ω ×ˢ (univ : Set Space)) := by
  refine ⟨o.op.prod isOpen_univ,?_⟩
  have e : (Ω ×ˢ (univ : Set Space))ᶜ = Ωᶜ ×ˢ univ := by ext; simp
  rw [e,interior_prod_eq,interior_univ,closure_prod_eq,closure_univ]
  exact prod_mono o.outside subset_rfl

theorem Flat.phase (h : Flat Ω f) :
    Flat (Ω ×ˢ (univ : Set Space)) (fun x => f x.1) :=
  ⟨h.smooth.comp contDiff_fst,fun x hx => h.zero x.1 (fun i => hx ⟨i,mem_univ _⟩)⟩

variable [FiniteDimensional ℝ E]

omit [NormedSpace ℝ F] in
theorem Growth.phase (o : Region Ω) (h : Growth Ω f) :
    Growth (Ω ×ˢ (univ : Set Space)) (fun x => f x.1) := by
  intro x hx
  have n : x.1 ∉ Ω := fun j => hx ⟨j,mem_univ _⟩
  obtain ⟨k,C,p,t⟩ := h x.1 n
  refine ⟨k,C,p,?_⟩
  have l : Tendsto Prod.fst (𝓝[Ω ×ˢ (univ : Set Space)] x) (𝓝[Ω] x.1) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuousAt_fst.continuousWithinAt,
      Eventually.mono self_mem_nhdsWithin fun _ m => m.1⟩
  filter_upwards [l.eventually t] with y hy
  obtain ⟨z,hz,e⟩ := o.op.isClosed_compl.exists_infDist_eq_dist ⟨x.1,n⟩ y.1
  have r : infDist y (Ω ×ˢ (univ : Set Space))ᶜ ≤ infDist y.1 Ωᶜ := by
    have m : (z,y.2) ∈ (Ω ×ˢ (univ : Set Space))ᶜ := fun i => hz i.1
    refine (infDist_le_dist_of_mem m).trans_eq ?_
    simp [Prod.dist_eq,e]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ infDist_nonneg r k)
    (norm_nonneg _)).trans hy

theorem Moderate.phase (o : Region Ω) (h : Moderate Ω f) :
    Moderate (Ω ×ˢ (univ : Set Space)) (fun x => f x.1) := by
  intro n
  induction n generalizing f with
  | zero => exact h.growth.phase o
  | succ n ih =>
    refine ⟨h.growth.phase o,fun x hx => (h.diff x.1 hx.1).comp x
      (hasFDerivAt_fst (𝕜:=ℝ)).differentiableAt,?_⟩
    intro v
    apply (ih (h.derive v.1)).congr o.phase.op
    intro x hx
    dsimp only
    erw [((h.diff x.1 hx.1).hasFDerivAt.comp x hasFDerivAt_fst).fderiv]
    rfl

omit [FiniteDimensional ℝ E] in
theorem Flat.add {g : E → F} (a : Flat Ω f) (b : Flat Ω g) :
    Flat Ω (fun x => f x + g x) :=
  ⟨a.smooth.add b.smooth,fun x hx => by rw [a.zero x hx,b.zero x hx,add_zero]⟩

omit [FiniteDimensional ℝ E] in
theorem Flat.sub {g : E → F} (a : Flat Ω f) (b : Flat Ω g) :
    Flat Ω (fun x => f x - g x) :=
  ⟨a.smooth.sub b.smooth,fun x hx => by rw [a.zero x hx,b.zero x hx,sub_zero]⟩

end Edge

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
