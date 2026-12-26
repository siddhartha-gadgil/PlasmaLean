/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphNormalTest

/-! # Weak gradient of a tangential contraction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift

variable (P : AmbientShift) {U : Set Space}

open scoped ContDiff

/-- Riesz representative on gradients of a compactly supported vector field. -/
def volumeLoad (U : Set Space) {Y : Space → Space} (c : Continuous Y)
    (k : HasCompactSupport Y) : gradientSpace U :=
  (gradientSpace U).orthogonalProjectionOnto
    ((show MemLp Y 2 (volume.restrict U) from c.memLp_of_hasCompactSupport k).toLp Y)

theorem volumeLoad_pair {Y : Space → Space} (c : Continuous Y)
    (k : HasCompactSupport Y) (v : gradientSpace U) :
    ⟪volumeLoad U c k,v⟫ = ∫ x in U, ⟪Y x,v.val x⟫ := by
  rw [volumeLoad,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,L2.inner_def]
  apply integral_congr_ae
  have m : MemLp Y 2 (volume.restrict U) := c.memLp_of_hasCompactSupport k
  filter_upwards [m.coeFn_toLp] with x h
  rw [h]

theorem volumeLoad_test {Y : Space → Space} (c : Continuous Y)
    (k : HasCompactSupport Y) (u : potentials) :
    ⟪volumeLoad U c k,testMap U u⟫ = ∫ x in U, ⟪Y x,gradient u.val x⟫ := by
  rw [volumeLoad_pair]
  apply integral_congr_ae
  filter_upwards [testVector_ae U u] with x h
  exact congrArg (fun z => ⟪Y x,z⟫) h

variable (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
  {Y : Space → Space} (c : ContDiff ℝ 1 Y) (k : HasCompactSupport Y)
  (sub : tsupport Y ⊆ U)

include mu inv sub

/-- Distributional generator identity on the completed energy space. Test against
a smooth vector field before differentiating to avoid assuming spatial derivatives. -/
theorem volumeLoad_rate (v : gradientSpace U) :
    HasDerivAt (fun t => ⟪volumeLoad U c.continuous k,P.pullGradient U t v⟫)
      (-(∫ x in U, ⟪fieldDiv Y x • P.generator x,v.val x⟫)) 0 := by
  let b := volumeLoad U c.continuous k
  let S := fun t => P.translatedLoad b (-t)
  have cs : ContDiff ℝ 1 S := by
    have h := P.translatedLoad_regular mu inv (n := 1)
      (fun u => volumeLoad_test (U := U) c.continuous k u) (by simpa using c) k
    simpa only [Nat.cast_one,S,b,Function.comp_def,id_eq] using h.comp (contDiff_id.neg)
  have ds (w : gradientSpace U) : HasDerivAt (fun t => ⟪b,P.pullGradient U t w⟫)
      ⟪deriv S 0,w⟫ 0 := by
    have d := ((cs.differentiable one_ne_zero 0).hasDerivAt.inner ℝ (hasDerivAt_const (0:ℝ) w))
    simpa only [S,translatedLoad,neg_neg,ContinuousLinearMap.adjoint_inner_left,inner_zero_right,
      zero_add] using d
  have cg := (continuous_fieldDiv c).smul P.generator_regular.continuous
  have kg : HasCompactSupport (fieldDiv Y • P.generator) := (div_support k).smul_right
  have eq : deriv S 0 = -volumeLoad U cg kg := by
    apply Frequency.test_ext
    intro u
    have hr := (P.integral_comp_rate u (continuous_fieldDiv c) (div_support k)).neg
    have ex : (fun t => ⟪b,P.pullGradient U t (testMap U u)⟫) =
        fun t => -(∫ x, u.val (P.move t x) * fieldDiv Y x) := by
      funext t
      rw [P.pullGradient_test mu inv,volumeLoad_test,interior_test c k sub]
      rfl
    have hu := ds (testMap U u)
    rw [ex] at hu
    rw [hu.unique hr,inner_neg_left,volumeLoad_test]
    congr 1
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have z := fieldDiv_vanish (isClosed_tsupport Y)
        (fun _ h => image_eq_zero_of_notMem_tsupport h) x (mt (@sub x) hx)
      simp [z])]
    apply integral_congr_ae
    filter_upwards with x
    change _ = ⟪fieldDiv Y x • P.generator x,gradient u.val x⟫
    rw [real_inner_smul_left,real_inner_comm,mul_comm]
  have h := ds v
  rw [eq,inner_neg_left,volumeLoad_pair] at h
  exact h

include c k in
/-- The strong angular derivative of the pulled weak gradient is the full weak
gradient of its contraction with the angular generator. -/
theorem weak_contraction {v w : gradientSpace U}
    (hv : HasDerivAt (fun t => P.pullGradient U t v) w 0) :
    (∫ x in U, ⟪Y x,w.val x⟫) = -(∫ x in U, fieldDiv Y x * ⟪P.generator x,v.val x⟫) := by
  have h := (hasDerivAt_const (0:ℝ) (volumeLoad U c.continuous k)).inner ℝ hv
  rw [inner_zero_left,add_zero,volumeLoad_pair] at h
  simpa only [real_inner_smul_left] using h.unique (P.volumeLoad_rate mu inv c k sub v)

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
