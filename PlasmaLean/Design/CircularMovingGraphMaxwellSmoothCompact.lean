/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothDelay
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Spatial regularization of Maxwell feedback -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate ContDiff

open scoped NNReal

theorem compact_histories {S : ℝ} {K : Set State} (cp : IsCompact K) (L : ℝ≥0) :
    IsCompact {u : History S | (∀ t, u t ∈ K) ∧ LipschitzWith L u} := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have eq : ContinuousMap.toFun '' {u : History S | (∀ t, u t ∈ K) ∧ LipschitzWith L u} =
        (univ.pi (fun _ : Window S => K)) ∩ {f : Window S → State |
          ∀ t s, dist (f t) (f s) ≤ L * dist t s} := by
      ext f
      constructor
      · rintro ⟨u,⟨a,b⟩,rfl⟩
        exact ⟨fun t _ => a t, fun t s => b.dist_le_mul t s⟩
      rintro ⟨a,b⟩
      have l : LipschitzWith L f := LipschitzWith.of_dist_le_mul b
      exact ⟨⟨f,l.continuous⟩,⟨fun t => a t (mem_univ _),l⟩,rfl⟩
    rw [eq]
    apply (isCompact_univ_pi fun _ => cp).inter_right
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le ((continuous_apply i).dist (continuous_apply j)) continuous_const
  exact (LipschitzWith.uniformEquicontinuous _ L (fun i => i.property.2)).equicontinuous

theorem compact_convex_orbit {K : Set State} (cp : IsCompact K) :
    IsCompact (closure (convexHull ℝ K)) :=
  isCompact_iff_totallyBounded_isComplete.mpr
    ⟨cp.totallyBounded.convexHull.closure,isClosed_closure.isComplete⟩

variable {S : ℝ}

def extend (p : 0 ≤ S) (x : History S) (r : ℝ) := x (projIcc 0 S p r)

theorem extend_cont (p : 0 ≤ S) (x : History S) : Continuous (extend p x) :=
  x.continuous.comp continuous_projIcc

theorem extend_val (p : 0 ≤ S) (x : History S) (r : Window S) : extend p x r = x r := by
  unfold extend
  rw [projIcc_val]

def back (p : 0 ≤ S) (x : History S) (r : ℝ) := free (-r) (extend p x r)

theorem back_integrable (p : 0 ≤ S) (x : History S) (a b : ℝ) :
    IntervalIntegrable (back p x) volume a b :=
  (back_cont (extend_cont p x)).intervalIntegrable _ _

def response (p : 0 ≤ S) (u : State) (x : History S) : History S :=
  ⟨fun t => interaction u (extend p x) t.val, (continuous_iff_continuousAt.mpr
    (fun t => (interaction_deriv u (extend_cont p x) t).continuousAt)).comp continuous_subtypeVal⟩

theorem response_causal (p : 0 ≤ S) (u : State) : Causal (response p u) := by
  intro t x y eq
  change u + (∫ s in (0:ℝ)..t.val, back p x s) = u + (∫ s in (0:ℝ)..t.val, back p y s)
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le t.property.1] at hr
  let z : Window S := ⟨r,hr.1,hr.2.trans t.property.2⟩
  change free (-r) (extend p x z) = free (-r) (extend p y z)
  rw [extend_val,extend_val,eq z hr.2]

theorem response_cont (p : 0 ≤ S) (u : State) : Continuous (response p u) := by
  refine LipschitzWith.continuous (K:=S.toNNReal) (LipschitzWith.of_dist_le_mul ?_)
  intro x y
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  change dist (u + ∫ s in (0:ℝ)..t.val, back p x s)
    (u + ∫ s in (0:ℝ)..t.val, back p y s) ≤ _
  rw [dist_add_left,dist_eq_norm,← intervalIntegral.integral_sub
    (back_integrable p x _ _) (back_integrable p y _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=dist x y) ?_).trans ?_
  · intro r _
    rw [← dist_eq_norm,back,back,(free _).isometry.dist_eq]
    exact ContinuousMap.dist_apply_le_dist _
  rw [sub_zero,abs_of_nonneg t.property.1,mul_comm,Real.coe_toNNReal _ p]
  exact mul_le_mul_of_nonneg_right t.property.2 dist_nonneg

theorem response_compact (p : 0 ≤ S) (u : State) {K : Set State} (cp : IsCompact K) :
    ∃ T : Set (History S), IsCompact T ∧
      ∀ x : History S, (∀ r, x r ∈ K) → response p u x ∈ T := by
  let J := insert (0 : State) ((fun y : ℝ × State => free (-y.1) y.2) '' (Icc 0 S ×ˢ K))
  have j : IsCompact J :=
    ((isCompact_Icc.prod cp).image (free_joint.comp₂ continuous_fst.neg continuous_snd)).insert _
  let D := closure (convexHull ℝ J)
  have z : IsCompact D := compact_convex_orbit j
  have inc : J ⊆ D := (subset_convexHull ℝ J).trans subset_closure
  let H := (fun y : ℝ × State => u + y.1 • y.2) '' (Icc 0 S ×ˢ D)
  have b : IsCompact H := (isCompact_Icc.prod z).image (by fun_prop)
  obtain ⟨C,hC⟩ := cp.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  refine ⟨_,compact_histories b C.toNNReal,fun x hx => ⟨?_,?_⟩⟩
  · intro t
    by_cases h : t.val = 0
    · refine ⟨(0,0),⟨⟨le_rfl,p⟩,inc (mem_insert _ _)⟩,?_⟩
      change u + (0:ℝ) • (0:State) = interaction u (extend p x) t.val
      simp [h,interaction]
    have q := lt_of_le_of_ne t.property.1 (Ne.symm h)
    have a : (⨍ r in Ioc 0 t.val, back p x r) ∈ D := by
      apply ((convex_convexHull ℝ J).closure).set_average_mem isClosed_closure
        (by simp [q]) (by simp) _ (back_integrable p x 0 t).1
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact inc (mem_insert_of_mem _ ⟨(r,extend p x r),
        ⟨⟨hr.1.le,hr.2.trans t.property.2⟩,hx _⟩,rfl⟩)
    refine ⟨(t.val,_),⟨t.property,a⟩,?_⟩
    change u + t.val • (⨍ r in Ioc 0 t.val, back p x r) =
      u + ∫ s in (0:ℝ)..t.val, back p x s
    rw [setAverage_eq,Real.volume_real_Ioc,sub_zero,max_eq_left q.le,
      smul_inv_smul₀ h,intervalIntegral.integral_of_le q.le]
  apply LipschitzWith.of_dist_le_mul
  intro r s
  change dist (u + ∫ t in (0:ℝ)..r.val, back p x t)
    (u + ∫ t in (0:ℝ)..s.val, back p x t) ≤ _ * dist r.val s.val
  rw [dist_add_left,dist_eq_norm,Real.dist_eq,intervalIntegral.integral_interval_sub_left
    (back_integrable p x _ _) (back_integrable p x _ _)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t _
  rw [back,(free _).norm_map]
  exact (hC _ (hx _)).trans (Real.le_coe_toNNReal _)

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
