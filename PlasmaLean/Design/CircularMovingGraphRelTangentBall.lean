/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentStock

/-! # Uniform particle inventory in any physical ball of bounded radius -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Sample
namespace Transit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {ψ : Space → ℝ} {t : ℝ}
variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)


def cost (S : ℝ) := (1+S^2)^2 * (4 * ∫ z, lamp 0 z)

theorem count_pos (t : ℝ) (z : Space) : 0 ≤ carriers (r.cells t z) := by
  have b := carrier_pos r t (SI.light • z)
  change 0 ≤ carriers (r.cells t (SI.light⁻¹ • SI.light • z)) at b
  rwa [inv_smul_smul₀ light_pos.ne'] at b

theorem count_int (t : ℝ) : Integrable (fun z => carriers (r.cells t z)) :=
  (integrable_comp_smul_iff volume _ (inv_ne_zero light_pos.ne')).mp (carriers_integrable r t)

theorem lamp_near {p z : Space} {S : ℝ} (h : z ∈ closedBall p S) :
    1 ≤ (1+S^2)^2 * lamp p z := by
  rw [mem_closedBall,dist_eq_norm] at h
  unfold lamp bell
  rw [← div_eq_mul_inv,one_le_div (by positivity)]
  have e : ‖(40:ℝ)⁻¹ • (z-p)‖ ≤ S := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ (40:ℝ)⁻¹)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (40:ℝ)⁻¹ ≤ 1)).trans h
  gcongr

theorem ball_control (sg : Singular L rate) (pl : 0 < Λ) (ht : t ∈ Icc 0 10)
    (p : Space) (S : ℝ) :
    (∫ z in closedBall p S, carriers (r.cells t z)) ≤ cost S := by
  let A := (1+S^2)^2
  let f (z : Space) := lamp p z * carriers (r.cells t z)
  have i : Integrable f := by
    refine (integrable_comp_smul_iff volume _ (inv_ne_zero light_pos.ne')).mp ?_
    exact load_int r (lamp_slow p) t
  have n (x) : 0 ≤ A * f x :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (bell_nonneg _) (count_pos r _ _))
  have a : (∫ z in closedBall p S, carriers (r.cells t z)) ≤ ∫ z, A * f z := by
    refine (integral_mono_ae (count_int r t).restrict (i.const_mul A).restrict ?_).trans
      (setIntegral_le_integral (i.const_mul A) (ae_of_all _ n))
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z m
    unfold f
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (count_pos ..) (lamp_near m)
  have e : (∫ z, lamp p z) = ∫ z, lamp 0 z := by
    simp only [lamp,sub_zero]
    exact integral_sub_right_eq_self (fun x => bell ((40:ℝ)⁻¹ • x)) p
  have w := model_stock r (lamp_slow p) (lamp_integrable p) sg pl ht
  rw [e] at w
  rw [integral_const_mul] at a
  exact a.trans (mul_le_mul_of_nonneg_left w (sq_nonneg _))


end Transit

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
