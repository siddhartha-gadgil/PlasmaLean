/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdComplement

/-! # Quadratic gradient prices at the two pressure transitions -/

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

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual

variable {O : Set Space} {g : ℝ → ℝ} {t : ℝ}

/-- The parameter K prices the gradient in the transition weight of
the actual pressure law. Near the inner face the outer fraction is one. -/
def TransitionPrice (O : Set Space) (g : ℝ → ℝ) (r K : ℝ) (T : Space → ℝ) : Prop :=
  ∀ z : Space, (g (T z) * (r * ‖gradient (fraction r O) z‖))^2 ≤
    K^2 * (T z * (fraction r O z * (1-fraction r O z)))

theorem Scale.inner_price (h : Scale g C) (b : Bornology.IsBounded O) (m : MeasurableSet O)
    (p : 0 < r) (k : 30 ≤ K) :
    TransitionPrice O g r K (fun _ => 1) := by
  intro z
  let t := fraction r O z
  have a : t ∈ Icc (0:ℝ) 1 := Mollifier.range p _ _
  have c := h.bounds (θ:=1) ⟨zero_le_one,le_rfl⟩
  have n := c.1
  have e := pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (show 0 ≤ r * ‖_root_.gradient (fraction r O) z‖ from by positivity)
      c.2) 2
  refine e.trans ?_
  have i : (30:ℝ)^2 ≤ K^2 := pow_le_pow_left₀ (by norm_num) k _
  have u := sub_nonneg.mpr a.2
  rcases le_total t (1/2) with l|l
  · have w := pow_le_pow_left₀ (by positivity) (grad_half b p z) 2
    rw [mul_pow 21,Real.sq_sqrt a.1] at w
    refine w.trans ?_
    rw [one_mul,← mul_assoc,mul_comm (K^2) t,mul_assoc,mul_comm (21^2)]
    apply mul_le_mul_of_nonneg_left _ a.1
    linarith only [i,mul_le_mul_of_nonneg_left l (sq_nonneg K)]
  have w := pow_le_pow_left₀ (by positivity) (grad_other b m p z) 2
  rw [mul_pow 21,Real.sq_sqrt u] at w
  refine w.trans ?_
  rw [one_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ u
  linarith only [i,mul_le_mul_of_nonneg_left l (sq_nonneg K)]

theorem Scale.outer_price (h : Scale g C) (b : Bornology.IsBounded O) (m : MeasurableSet O)
    (p : 0 < r) (k : 53 ≤ K) (u : C^2 ≤ K^2 * 0.75) :
    TransitionPrice O g r K (fraction r O) := by
  intro z
  let t := fraction r O z
  have a : t ∈ Icc (0:ℝ) 1 := Mollifier.range p _ _
  have c := h.bounds a
  have n := c.1
  have i : (53:ℝ)^2 ≤ K^2 := pow_le_pow_left₀ (by norm_num) k _
  change (g t * (r * ‖_root_.gradient (fraction r O) z‖))^2 ≤ K^2 * (t * (t * (1-t)))
  rcases le_total t (1/4) with l|l
  · apply (pow_le_pow_left₀ (by positivity) (h.gradient b p a le_rfl) 2).trans
    rw [mul_pow,← mul_assoc t,← sq t,mul_comm (t^2),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg t)
    linarith only [u,mul_le_mul_of_nonneg_left l (sq_nonneg K)]
  have e := pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (show 0 ≤ r * ‖_root_.gradient (fraction r O) z‖ from by positivity)
      c.2) 2
  refine e.trans ?_
  rw [← mul_assoc t,← sq t]
  rcases le_total t 0.4 with s|s
  · have j := gradient_mass b p (A:=4.5) (by norm_num) (z₀:=z) (Θ:=t) le_rfl
      (upper_warm.trans l)
    refine (pow_le_pow_left₀ (by positivity) j 2).trans ?_
    rw [mul_pow,mul_comm (t^2),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith only [i,mul_le_mul_of_nonneg_left s (sq_nonneg K)]
  have j := pow_le_pow_left₀ (by positivity) (grad_other b m p z) 2
  rw [mul_pow 21,Real.sq_sqrt (sub_nonneg.mpr a.2)] at j
  refine j.trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr a.2)
  exact le_trans (by norm_num : (21:ℝ)^2 ≤ 53^2 * 0.4^2)
    (mul_le_mul i (pow_le_pow_left₀ (by norm_num) s 2) (sq_nonneg _) (sq_nonneg _))

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
