/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionAeError

/-! # Scaling a detector without scaling its derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {D O U W : Set Space} {z X : Space} {M h δ : ℝ} {g : Space → ℝ}

/-- The normalized coordinate transform has one common positive
Jacobian factor for all spatial integrals and preserves null sets. -/
theorem blow_up (z : Space) (p : 0 < h) :
    QuasiMeasurePreserving (fun y : Space => z+h • y) volume volume ∧
    ∃ m : ℝ, 0 < m ∧ ∀ f : Space → ℝ, (∫ y, f (z+h • y)) = m * ∫ x, f x := by
  refine ⟨(quasiMeasurePreserving_add_left volume z).comp
    (Measure.quasiMeasurePreserving_smul volume p.ne'),|(h ^ Module.finrank ℝ Space)⁻¹|,
    by positivity,?_⟩
  intro f
  have j := Measure.integral_comp_smul volume (fun x => f (z+x)) h
  rw [integral_add_left_eq_self,smul_eq_mul] at j
  exact j

/-- Multiplying a shrinking detector by its radius leaves its gradient
pairing unchanged in the normalized variables. -/
theorem scaled_probe (c : ContDiff ℝ ∞ g) (k : HasCompactSupport g)
    (s : tsupport g ⊆ ball (0:Space) 1) (n : ∀ x, 0 ≤ g x)
    (z : Space) (p : 0 < h) :
    ∃ G : Space → ℝ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧ tsupport G ⊆ ball z h ∧
      (∀ x, 0 ≤ G x) ∧ (∀ y, G (z+h • y) = h * g y) ∧
      ∀ y V, fderiv ℝ G (z+h • y) V = fderiv ℝ g y V := by
  let f (x : Space) := h⁻¹ • (x-z)
  let e (y : Space) := z+h • y
  have a (y) : f (e y) = y := by simp [f,e,inv_smul_smul₀ p.ne']
  have b (x) : e (f x) = x := by simp [e,f,smul_inv_smul₀ p.ne']
  let G (x : Space) := h * g (f x)
  have cp := IsCompact.image (show IsCompact (tsupport g) from k)
    (show Continuous e by unfold e; fun_prop)
  have u : Function.support G ⊆ e '' tsupport g := by
    intro x hx
    exact ⟨f x,subset_tsupport _ (show g (f x) ≠ 0 from fun y => hx (by simp [G,y])),b x⟩
  have q : e '' tsupport g ⊆ ball z h := by
    rintro _ ⟨y,hy,rfl⟩
    rw [mem_ball,dist_eq_norm,show e y = z+h • y from rfl,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg p.le]
    exact mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp (s hy))
  have cf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  refine ⟨G,contDiff_const.mul (c.comp cf),
    HasCompactSupport.of_support_subset_isCompact cp u,
    (closure_minimal u cp.isClosed).trans q,fun _ => mul_nonneg p.le (n _),
    fun y => congrArg (fun x => h * g x) (a y),?_⟩
  intro y V
  have j := ((hasFDerivAt_id (𝕜:=ℝ) (e y)).sub_const z).const_smul h⁻¹
  have v := (((c.differentiable (by simp) (f (e y))).hasFDerivAt.comp (e y) j).const_mul h)
  have w : fderiv ℝ G (e y) = _ := v.fderiv
  change fderiv ℝ G (e y) V = _
  rw [w,a y]
  change h * fderiv ℝ g y (h⁻¹ • V) = _
  rw [map_smul,smul_eq_mul,mul_inv_cancel_left₀ p.ne']

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
