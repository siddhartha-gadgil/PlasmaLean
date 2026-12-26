/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingEnergyGradientLocal

/-! # Decaying finite-energy potentials lie in the weak gradient space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields MeasureTheory Metric
open CoilControl.SmoothBoundary
open scoped RealInnerProductSpace

variable {D : Set Space} {z : ShellL2 D}

/-- The auxiliary bump prevents the potential cutoff from losing a possible
contribution at zeros of the potential. On each fixed ball it eventually equals one. -/
theorem decaying_test {u : Space → ℝ} (cu : ContDiff ℝ 1 u)
    (dec : Tendsto u (cocompact Space) (𝓝 0))
    (hz : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫ x in D, fderiv ℝ φ x (z x)) = 0)
    (iu : Integrable (fun x => fderiv ℝ u x (z x)) (volume.restrict D)) :
    (∫ x in D, fderiv ℝ u x (z x)) = 0 := by
  let b : ℕ → ContDiffBump (0 : Space) := fun n =>
    ⟨n+1,n+2,by positivity,by linarith⟩
  let S (n : ℕ) := {x | 0 < (u*u + (⇑(b n))*(⇑(b n))) x}
  have ms (n) : MeasurableSet (S n) := by
    have c := (cu.continuous.mul cu.continuous).add ((b n).continuous.mul (b n).continuous)
    exact isOpen_lt continuous_const c |>.measurableSet
  let f (x : Space) := fderiv ℝ u x (z x)
  have vanish (n) : (∫ x in D, (S n).indicator f x) = 0 :=
    localize_test cu dec (b n).contDiff (b n).hasCompactSupport hz iu
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence
    (F := fun n => (S n).indicator f) _ (fun n => (iu.indicator (ms n)).aestronglyMeasurable)
    iu.norm ?_ ?_) (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (vanish n).symm))
  · intro n
    filter_upwards with x
    exact norm_indicator_le_norm_self _ _
  · filter_upwards with x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (dist x 0))]
      with n hn
    have he : b n x = 1 := (b n).one_of_mem_closedBall (by
      change dist x 0 ≤ (n : ℝ)+1
      exact hn.trans (le_add_of_nonneg_right zero_le_one))
    have hx : x ∈ S n := by
      change 0 < u x*u x + b n x*b n x
      rw [he]
      nlinarith [sq_nonneg (u x)]
    exact (indicator_of_mem hx f).symm

theorem energy_gradient (md : MeasurableSet D) (a : HarmonicSide D)
    (ma : MemLp a.Y 2 (volume.restrict D)) :
    ma.toLp a.Y ∈ gradientSpace D := by
  unfold gradientSpace
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  intro z hz
  have test (φ : Space → ℝ) (c : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
      (∫ x in D, fderiv ℝ φ x (z x)) = 0 := by
    have h := (Submodule.mem_orthogonal' _ _).mp hz _
      (Submodule.subset_span (show (test_gradient_mem D c k).toLp (gradient φ) ∈
        testGradients D from ⟨φ,c,k,rfl⟩))
    rw [shell_inner] at h
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards with x
    rw [real_inner_comm,inner_gradient_left]
  have eq : (fun x => ⟪z x,(ma.toLp a.Y) x⟫) =ᵐ[volume.restrict D]
      fun x => fderiv ℝ a.u x (z x) := by
    filter_upwards [ae_restrict_mem md,ma.coeFn_toLp] with x hx he
    rw [he,a.grad x hx,real_inner_comm]
  rw [L2.inner_def,integral_congr_ae eq]
  exact decaying_test a.cu a.decay test ((L2.integrable_inner z (ma.toLp a.Y)).congr eq)

end PlasmaLean.Circular.Construction.Flow.Persist
