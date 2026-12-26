/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSpectralTrials
public import PlasmaLean.Design.CircularMovingSpectralDensity

/-! # Splitting the normalized trial space into two surface spaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open Set Filter Topology

/-- The two traces separately, with the product norm. -/
abbrev SurfacePair := ScalarModes × ScalarModes


/-- Interleave separate signed modes by the Boolean surface tag. -/
def joinModes (y : SurfacePair) : Spectral :=
  ⟨fun j => if j.1 then y.2 j.2 else y.1 j.2,by
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    apply (memℓp_gen_iff hp).mpr
    apply (summable_prod_of_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)).mpr
    refine ⟨?_,(hasSum_fintype _).summable⟩
    rintro (_|_)
    · exact (memℓp_gen_iff hp).mp (lp.memℓp y.1)
    · exact (memℓp_gen_iff hp).mp (lp.memℓp y.2)⟩

/-- Algebraic splitting before equipping the product with the maximum norm. -/
def splitModes : Spectral ≃ₗ[ℝ] SurfacePair where
  toFun x := (component false x, component true x)
  invFun := joinModes
  left_inv x := by
    ext ⟨b,k⟩
    cases b <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Splitting into the two faces is orthogonal in the normalized Hilbert norm. -/
theorem component_norm_sq (x : Spectral) :
    ‖x‖^2 = ‖component false x‖^2 + ‖component true x‖^2 := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have eq := (lp.hasSum_norm hp x).tsum_eq.symm
  rw [((lp.hasSum_norm hp x).summable).tsum_prod,tsum_fintype,Fintype.sum_bool,add_comm] at eq
  have h : ‖x‖ ^ (2:ENNReal).toReal =
      ‖component false x‖ ^ (2:ENNReal).toReal + ‖component true x‖ ^ (2:ENNReal).toReal :=
    eq.trans (congrArg₂ (· + ·) (lp.hasSum_norm hp (component false x)).tsum_eq
      (lp.hasSum_norm hp (component true x)).tsum_eq)
  norm_num at h
  exact h

theorem split_bound (x : Spectral) : ‖splitModes x‖ ≤ ‖x‖ := by
  change ‖(component false x,component true x)‖ ≤ ‖x‖
  rw [Prod.norm_def]
  have h := component_norm_sq x
  exact max_le (by nlinarith [norm_nonneg x,sq_nonneg ‖component true x‖])
    (by nlinarith [norm_nonneg x,sq_nonneg ‖component false x‖])

/-- Equivalence from normalized Hilbert coordinates to separate surface fields. -/
def separate : Spectral ≃L[ℝ] SurfacePair :=
  splitModes.toContinuousLinearEquivOfContinuous
    (splitModes.toLinearMap.mkContinuous 1 (fun x => by simpa using split_bound x)).continuous

theorem separate_apply (x : Spectral) : separate x = (component false x,component true x) := rfl

theorem separate_upper (x : Spectral) : ‖separate x‖^2 ≤ ‖x‖^2 :=
  pow_le_pow_left₀ (norm_nonneg _) (split_bound x) 2

theorem separate_lower (x : Spectral) : ‖x‖^2 ≤ 2 * ‖separate x‖^2 := by
  rw [component_norm_sq,two_mul]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le (separate x)) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (separate x)) 2)

/-- Trial synthesis on the product space. -/
def pairBuild (s n : ℕ) :=
  separate.toLinearEquiv.toLinearMap.comp (build s (square n))

/-- The corresponding finite-dimensional displacement space. -/
def pairTrials (s n : ℕ) : Submodule ℝ SurfacePair := LinearMap.range (pairBuild s n)

theorem pairTrials_finite (s n : ℕ) : FiniteDimensional ℝ (pairTrials s n) := by
  unfold pairTrials
  infer_instance

theorem pairTrials_mono (s : ℕ) : Monotone (pairTrials s) := by
  rintro n m h _ ⟨z,rfl⟩
  obtain ⟨w,hw⟩ := trials_mono s h (show build s (square n) z ∈ trials s n from ⟨z,rfl⟩)
  exact ⟨w,congrArg separate hw⟩

theorem pairTrials_dense (s : ℕ) : Dense (⋃ n, (pairTrials s n : Set SurfacePair)) := by
  intro y
  obtain ⟨x,rfl⟩ := separate.surjective y
  apply mem_closure_of_tendsto (separate.continuous.continuousAt.tendsto.comp
    (truncation_tendsto s x))
  exact Eventually.of_forall fun n => mem_iUnion.mpr ⟨n,readModes s (square n) x,rfl⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
