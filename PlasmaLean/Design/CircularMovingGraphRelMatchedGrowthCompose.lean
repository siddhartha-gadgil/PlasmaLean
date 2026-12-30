/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedGrowthAlgebra

/-! # Smooth functions of the local scale and rescaled momentum -/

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

theorem Moderate.compose (o : IsOpen Ω) (a : Moderate Ω f)
    {u : F → G} (c : ContDiff ℝ ∞ u)
    (r : HasCompactSupport u ∨ ∃ K : Set F, IsCompact K ∧ MapsTo f Ω K) :
    Moderate Ω (fun x => u (f x)) := by
  intro n
  induction n generalizing G with
  | zero =>
    rcases r with h|⟨K,h,z⟩
    · obtain ⟨C,b⟩ := c.continuous.bounded_above_of_compact_support h
      exact Growth.bound (C:=C) fun _ _ => b _
    obtain ⟨C,b⟩ := h.exists_bound_of_continuousOn c.continuous.continuousOn
    exact Growth.bound (C:=C) fun _ e => b _ (z e)
  | succ n ih =>
    have t : Growth Ω (fun x => u (f x)) := by
      rcases r with h|⟨K,h,z⟩
      · obtain ⟨C,b⟩ := c.continuous.bounded_above_of_compact_support h
        exact Growth.bound (C:=C) fun _ _ => b _
      obtain ⟨C,b⟩ := h.exists_bound_of_continuousOn c.continuous.continuousOn
      exact Growth.bound (C:=C) fun _ e => b _ (z e)
    obtain ⟨d,e⟩ := contDiff_infty_iff_fderiv.mp c
    refine ⟨t,fun x hx => (d _).comp x (a.diff x hx),?_⟩
    intro v
    have b := ih e (r.imp_left fun h => h.fderiv ℝ)
    apply ((a.derive v n).bilinear o b (ContinuousLinearMap.apply ℝ G)).congr o
    intro x hx
    dsimp only
    erw [fderiv_comp x (d _) (a.diff x hx)]
    rfl

theorem Moderate.smul {k : E → ℝ} (o : IsOpen Ω) (a : Moderate Ω k) (b : Moderate Ω f) :
    Moderate Ω (fun x => k x • f x) :=
  a.bilinear o b (ContinuousLinearMap.lsmul ℝ ℝ)

theorem Moderate.mul {a b : E → ℝ} (o : IsOpen Ω) (h : Moderate Ω a) (k : Moderate Ω b) :
    Moderate Ω (fun x => a x * b x) :=
  h.smul o k

theorem Moderate.pow {a : E → ℝ} (o : IsOpen Ω) (h : Moderate Ω a) (n : ℕ) :
    Moderate Ω (fun x => a x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using
      (Moderate.smooth (Ω:=Ω) (contDiff_const (c:=(1:ℝ))))
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul o h

end Edge

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
