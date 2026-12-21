/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRigidConstruction

/-! # Pointwise analytic superposition on the path space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Picard
open Metric Topology
open scoped NNReal ENNReal

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev PathTime := Set.Icc (0:ℝ) 1

omit [NormedSpace ℝ E] in
private theorem update_eval {ι : Type} [DecidableEq ι] (m : ι → C(PathTime,E))
    (i : ι) (x : C(PathTime,E)) (t : PathTime) :
    (fun j => Function.update m i x j t) = Function.update (fun j => m j t) i (x t) := by
  funext j
  by_cases e : j = i <;> simp [e]

variable {n : ℕ} (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)

private def pointwise : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => C(PathTime,E)) C(PathTime,F) where
  toFun m := ⟨fun t => p (fun i => m i t),
    p.cont.comp (continuous_pi fun i => (m i).continuous)⟩
  map_update_add' := by
    intro _ m i x y
    apply ContinuousMap.ext
    intro t
    change p (fun j => Function.update m i (x+y) j t) =
      p (fun j => Function.update m i x j t) + p (fun j => Function.update m i y j t)
    rw [update_eval,update_eval,update_eval,ContinuousMap.add_apply,p.map_update_add]
  map_update_smul' := by
    intro _ m i c x
    apply ContinuousMap.ext
    intro t
    change p (fun j => Function.update m i (c • x) j t) =
      c • p (fun j => Function.update m i x j t)
    rw [update_eval,update_eval,ContinuousMap.smul_apply,p.map_update_smul]

private theorem pointwise_bound (m : Fin n → C(PathTime,E)) :
    ‖pointwise p m‖ ≤ ‖p‖ * ∏ i, ‖m i‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  exact (p.le_opNorm (fun i => m i t)).trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (m i).norm_coe_le_norm t))
    (norm_nonneg _))

private def pathCoeff : ContinuousMultilinearMap ℝ (fun _ : Fin n => C(PathTime,E)) C(PathTime,F) :=
  (pointwise p).mkContinuous ‖p‖ (pointwise_bound p)

private theorem coeff_norm : ‖pathCoeff p‖ ≤ ‖p‖ :=
  (pointwise p).mkContinuous_norm_le (norm_nonneg _) (pointwise_bound p)

variable [CompleteSpace F]

/-- The local power series acts on paths through the same pointwise
coefficients, with no loss of radius from the uniform norm. -/
theorem superpose {f : E → F} {x : E} (h : AnalyticAt ℝ f x) :
    ∃ S : C(Set.Icc (0:ℝ) 1,E) → C(Set.Icc (0:ℝ) 1,F),
      AnalyticAt ℝ S (ContinuousMap.const _ x) ∧
      ∀ᶠ g in 𝓝 (ContinuousMap.const (Set.Icc (0:ℝ) 1) x), ∀ t, S g t = f (g t) := by
  obtain ⟨a,R,ha⟩ := h
  obtain ⟨r,hr,lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ha.r_pos
  obtain ⟨C,_,bd⟩ := a.norm_mul_pow_le_of_lt_radius (lt.trans_le ha.r_le)
  let b : FormalMultilinearSeries ℝ C(PathTime,E) C(PathTime,F) := fun n => pathCoeff (a n)
  have rad : (r:ℝ≥0∞) ≤ b.radius :=
    b.le_radius_of_bound C fun n =>
      (mul_le_mul_of_nonneg_right (coeff_norm (a n)) (by positivity)).trans (bd n)
  have zero : HasFPowerSeriesOnBall b.sum b 0 (r:ℝ≥0∞) := by
    refine ⟨rad,hr,fun {y} hy => ?_⟩
    rw [zero_add]
    exact b.hasSum (eball_subset_eball rad hy)
  let c := ContinuousMap.const PathTime x
  have trans := zero.comp_sub c
  rw [zero_add] at trans
  refine ⟨fun g => b.sum (g-c),trans.analyticAt,?_⟩
  filter_upwards [eball_mem_nhds c hr] with g hg
  intro t
  have mem : g t ∈ eball x R := by
    apply eball_subset_eball lt.le
    rw [eball_coe] at hg ⊢
    exact (ContinuousMap.dist_apply_le_dist (f := g) (g := c) t).trans_lt (mem_ball.mp hg)
  have sum := (ContinuousMap.evalCLM ℝ t).hasSum (trans.hasSum_sub hg)
  exact sum.unique (ha.hasSum_sub mem)

end PlasmaLean.Circular.Construction.Flow.Picard
