/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitTensor
public import PlasmaLean.Design.CircularMovingGraphRegularityChange

/-! # Translated graph metric with sharp high-order estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Filter Topology MeasureTheory Real Metric
open CoilControl CoilControl.Newton
open scoped ContDiff fwdDiff



open Frequency

namespace AmbientShift

variable (P : AmbientShift) {q n : ℕ} {K : Set Space} {U : Space → Space}

/-- Jacobian profile from a single top-order energy hypothesis. -/
theorem orbitJac_profile (cu : ContDiff ℝ (q+1) U)
    (ku : HasCompactSupport U) (energy :
      Summable (fun j : ℕ => ((2:ℝ)^j)^(2*n+1) * motionEnergy (shiftedMotion P U (n+1) j))) :
    DyProfile q n K (fun x t => fderiv ℝ (U ∘ P.move t) x) := by
  have d : ContDiff ℝ 1 U := cu.of_le (by simp)
  have c : ContDiff ℝ q (Function.uncurry (fun x t => fderiv ℝ (U ∘ P.move t) x)) := by
    have e : ContDiff ℝ (q+1) (Function.uncurry (fun p : Space × ℝ => U ∘ P.move p.2)) :=
      cu.comp ((P.smooth.of_le (by simp)).comp (contDiff_fst.snd.prodMk contDiff_snd))
    exact e.fderiv contDiff_fst le_rfl
  have ca (t) : Continuous (fun x => fderiv ℝ (U ∘ P.move t) x) :=
    c.continuous.comp (continuous_id.prodMk (continuous_const (y := t)))
  refine ⟨ca,fun _ _ => c.contDiffAt,fun k hk0 a => ?_⟩
  have sq := P.orbitJac_square d ku energy
  have st := P.orbitJac_shift d ku
  obtain ⟨C,p,b⟩ := st k a
  let y (j : ℕ) (x : Space) := Δ_[dyStep j] ^[k] (fun t => fderiv ℝ (U ∘ P.move t) x)
    (a • dyStep j)
  have bound j : (∫ x in K, ‖y j x‖^2) ≤ C^2 * ‖Δ_[dyStep j] ^[k] (P.orbitJac d ku) 0‖^2 := by
    have m := P.orbitJac_point_mass d ku k j (a • dyStep j)
    change _ = ∫ x, ‖y j x‖^2 at m
    refine le_trans (b := ∫ x, ‖y j x‖^2) ?_ ?_
    · apply setIntegral_le_integral _ (.of_forall fun _ => sq_nonneg _)
      have i : ∀ t, HasCompactSupport (fun x => Δ_[dyStep j] ^[k]
          (fun z => fderiv ℝ (U ∘ P.move z) x) t) := by
        clear b m y hk0
        induction k with
        | zero => exact fun t => (ku.comp_homeomorph (P.homeomorph t)).fderiv ℝ
        | succ k ih =>
          intro t
          simp only [Function.iterate_succ_apply',fwdDiff]
          exact (ih _).sub (ih _)
      have cy : Continuous (y j) :=
        continuous_delta (A := fun x t => fderiv ℝ (U ∘ P.move t) x) ca _ _ _
      have ml := cy.memLp_of_hasCompactSupport (p := 2) (μ := volume) (i _)
      exact (memLp_two_iff_integrable_sq_norm ml.aestronglyMeasurable).mp ml
    · rw [← m,← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (b _ a le_rfl) _
  refine ⟨fun j => continuous_delta (A := fun x t => fderiv ℝ (U ∘ P.move t) x) ca _ _ _,
    fun hk => ?_,fun hk => ?_⟩
  · obtain ⟨B,_,h⟩ := st.orders sq hk
    refine ⟨C^2*B^2,by positivity,fun j => (bound j).trans ?_⟩
    rw [mul_assoc,← mul_pow B]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h j) _) (sq_nonneg _)
  · subst k
    apply (sq.mul_left (C^2)).of_nonneg_of_le
      (fun _ => mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
    intro j
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (bound j) (by positivity)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {u : X}

theorem graphJac_profile (hK : IsCompact K) (p : n ≤ 2*q)
    (cu : ContDiff ℝ (q+1) (D u)) (ku : HasCompactSupport (D u)) (energy :
      Summable (fun j : ℕ => ((2:ℝ)^j)^(2*n+1) * motionEnergy (shiftedMotion P (D u) (n+1) j))) :
    DyProfile q n K (fun x t => GraphMetric.jac D u (P.move t x)) := by
  have b : DyProfile q n K (fun x t => P.backward t x) :=
    DyProfile.smooth hK (fun t => P.backward_smooth.continuous.comp
      ((continuous_const (y := t)).prodMk continuous_id)) (fun _ _ =>
        ((P.backward_smooth.of_le (by simp)).comp
          (contDiff_snd.prodMk contDiff_fst)).contDiffAt)
  have e : (fun x t => GraphMetric.jac D u (P.move t x)) =
      (fun x t => ContinuousLinearMap.id ℝ Space +
        (fderiv ℝ (D u ∘ P.move t) x).comp (P.backward t x)) := by
    funext x t
    have d := (cu.of_le (by simp : 1 ≤ (q : WithTop ℕ∞)+1)).differentiable one_ne_zero
    change fderiv ℝ (id + D u) (P.move t x) = _
    rw [fderiv_add (differentiableAt_id) (d _),fderiv_id,
      fderiv_comp x (d _) ((P.regular t).differentiable (by simp) _),
      ContinuousLinearMap.comp_assoc]
    change _ = _ + (fderiv ℝ (D u) _).comp ((P.jac t x).comp (P.backward t x))
    rw [P.jac_backward]
    rfl
  rw [e]
  have i : DyProfile q n K (fun _ _ => ContinuousLinearMap.id ℝ Space) :=
    DyProfile.smooth hK (fun _ => continuous_const) (fun _ _ => contDiffAt_const)
  exact i.add hK ((P.orbitJac_profile (K := K) cu ku energy).bilinear hK p
    (ContinuousLinearMap.compL ℝ Space Space Space) b)

/-- The full physical metric of the graph, transported by the angular shift,
retains the high-order L² estimates of the displacement alone. -/
theorem graphMetric_profile (hK : IsCompact K) (p : n ≤ 2*q)
    (cu : ContDiff ℝ (q+1) (D u)) (ku : HasCompactSupport (D u)) (energy :
      Summable (fun j : ℕ => ((2:ℝ)^j)^(2*n+1) * motionEnergy (shiftedMotion P (D u) (n+1) j)))
    (inv : ∀ x, (GraphMetric.jac D u x).IsInvertible)
    (pos : ∀ x, 0 < (GraphMetric.jac D u x).det) :
    DyProfile q n K (fun x t => P.shiftMatrix (GraphMetric.metric D u) t x) := by
  have b : DyProfile q n K (fun x t => P.backward t x) :=
    DyProfile.smooth hK (fun t => P.backward_smooth.continuous.comp
      ((continuous_const (y := t)).prodMk continuous_id)) (fun _ _ =>
        ((P.backward_smooth.of_le (by simp)).comp
          (contDiff_snd.prodMk contDiff_fst)).contDiffAt)
  have r : DyProfile q n K (fun x t => P.piolaMatrix t x) :=
    DyProfile.smooth hK (fun t => P.piolaMatrix_smooth.continuous.comp
      ((continuous_const (y := t)).prodMk continuous_id)) (fun _ _ =>
        ((P.piolaMatrix_smooth.of_le (by simp)).comp
          (contDiff_snd.prodMk contDiff_fst)).contDiffAt)
  have c : Continuous (GraphMetric.jac D u) :=
    (contDiff_id.add cu).continuous_fderiv (by simp)
  have m := (P.graphJac_profile D hK p cu ku energy).tensor hK p
    (c.comp (P.smooth.continuous.comp (continuous_snd.prodMk continuous_fst)))
    (fun _ _ => inv _) (fun _ _ => pos _)
  let adj : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  let L := ContinuousLinearMap.compL ℝ Space Space Space
  exact r.bilinear hK p L (m.bilinear hK p L (b.linear hK adj))
