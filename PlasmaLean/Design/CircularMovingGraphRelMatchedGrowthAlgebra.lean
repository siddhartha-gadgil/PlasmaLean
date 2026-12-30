/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedGrowth

/-! # The algebra of functions with moderate growth at a vacuum boundary -/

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

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem Growth.add {g : E → F} (a : Growth Ω f) (b : Growth Ω g) :
    Growth Ω (fun x => f x + g x) := by
  intro x hx
  obtain ⟨n,C,_,p⟩ := a x hx
  obtain ⟨m,A,_,q⟩ := b x hx
  refine ⟨n+m,C+A,by positivity,?_⟩
  filter_upwards [p,q,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x zero_lt_one)] with y i j l
  have e : infDist y Ωᶜ ≤ 1 :=
    (infDist_le_dist_of_mem (show x ∈ Ωᶜ from hx)).trans (mem_ball.mp l).le
  have u : 0 ≤ infDist y Ωᶜ := infDist_nonneg
  apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg u _)).trans
  rw [add_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one u e (Nat.le_add_right _ _)) (norm_nonneg _)).trans i)
    ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one u e (Nat.le_add_left _ _))
      (norm_nonneg _)).trans j)

omit [NormedSpace ℝ E] in
theorem Growth.bilinear (a : Growth Ω f) (b : Growth Ω g) (B : F →L[ℝ] G →L[ℝ] H) :
    Growth Ω (fun x => B (f x) (g x)) := by
  intro x hx
  obtain ⟨n,C,_,p⟩ := a x hx
  obtain ⟨m,A,_,q⟩ := b x hx
  refine ⟨n+m,‖B‖ * (C*A),by positivity,?_⟩
  filter_upwards [p,q] with y i j
  have u : 0 ≤ infDist y Ωᶜ := infDist_nonneg
  apply (mul_le_mul_of_nonneg_right (B.le_opNorm₂ _ _) (pow_nonneg u _)).trans
  rw [pow_add]
  exact le_trans (by ring_nf; exact le_rfl)
    (mul_le_mul_of_nonneg_left (mul_le_mul i j (by positivity) (by positivity)) (norm_nonneg B))


theorem Jet.lower {n : ℕ} (h : Jet Ω (n+1) f) : Jet Ω n f := by
  induction n generalizing f with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1,h.2.1,fun v => ih (h.2.2 v)⟩

theorem Jet.add {n : ℕ} {g : E → F} (o : IsOpen Ω) (a : Jet Ω n f) (b : Jet Ω n g) :
    Jet Ω n (fun x => f x + g x) := by
  induction n generalizing f g with
  | zero => exact Growth.add a b
  | succ n ih =>
    refine ⟨a.1.add b.1,fun x hx => (a.2.1 x hx).add (b.2.1 x hx),?_⟩
    intro v
    apply (ih (a.2.2 v) (b.2.2 v)).congr o
    intro x hx
    dsimp only
    erw [((a.2.1 x hx).hasFDerivAt.add (b.2.1 x hx).hasFDerivAt).fderiv]
    rfl

theorem Jet.bilinear {n : ℕ} (o : IsOpen Ω) (a : Jet Ω n f) (b : Jet Ω n g)
    (B : F →L[ℝ] G →L[ℝ] H) :
    Jet Ω n (fun x => B (f x) (g x)) := by
  induction n generalizing f g with
  | zero => exact Growth.bilinear a b B
  | succ n ih =>
    have w (x : E) (hx : x ∈ Ω) := B.hasFDerivAt_of_bilinear
      (a.2.1 x hx).hasFDerivAt (b.2.1 x hx).hasFDerivAt
    refine ⟨a.1.bilinear b.1 B,fun x hx => (w x hx).differentiableAt,?_⟩
    intro v
    have d := ih a.lower (b.2.2 v)
    have e := ih (a.2.2 v) b.lower
    apply (d.add o e).congr o
    intro x hx
    dsimp only
    rw [(w x hx).fderiv]
    rfl

theorem Moderate.add {g : E → F} (o : IsOpen Ω) (a : Moderate Ω f) (b : Moderate Ω g) :
    Moderate Ω (fun x => f x + g x) := fun n => (a n).add o (b n)

theorem Moderate.bilinear (o : IsOpen Ω) (a : Moderate Ω f) (b : Moderate Ω g)
    (B : F →L[ℝ] G →L[ℝ] H) :
    Moderate Ω (fun x => B (f x) (g x)) := fun n => (a n).bilinear o (b n) B

end Edge

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
