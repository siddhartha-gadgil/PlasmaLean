/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTravelJet
public import TauCeti.Analysis.InnerProductSpace.Harmonic.IteratedFDeriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Analytic.IteratedFDeriv

/-! # Uniform Taylor bounds for bounded harmonic functions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PlasmaLean.Circular.Construction.Flow.Cauchy

namespace HarmonicLift
open ContinuousMultilinearMap

open InnerProductSpace
def jetAxis (i : Fin 3) : Space := EuclideanSpace.single i 1
def jetProj (i : Fin 3) : Vector3 →L[ℂ] ℂ := ContinuousLinearMap.proj i

variable {n : ℕ} (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => Space) ℝ)

def liftJet : ContinuousMultilinearMap ℂ (fun _ : Fin n => Vector3) ℂ :=
  ∑ r : Fin n → Fin 3, (p (fun i => jetAxis (r i)) : ℂ) •
    (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
      (fun i => jetProj (r i))

theorem liftJet_norm : ‖liftJet p‖ ≤ 3^n * ‖p‖ := by
  have axis (b : Fin 3) : ‖jetAxis b‖ = 1 := by simp [jetAxis]
  have proj (b : Fin 3) : ‖jetProj b‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro w
    rw [one_mul]; exact norm_le_pi_norm w b
  unfold liftJet
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g := fun _ : Fin n → Fin 3 => ‖p‖) ?_).trans_eq ?_)
  · intro r _
    have hp := p.le_opNorm (fun i => jetAxis (r i))
    simp only [axis, Finset.prod_const_one, mul_one] at hp
    rw [norm_smul, Complex.norm_real]
    refine (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans
      (mul_le_of_le_one_right (norm_nonneg _) ?_)
    refine ((ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).norm_compContinuousLinearMap_le
      (E := fun _ => Vector3) (fun i => jetProj (r i))).trans ?_
    rw [norm_mkPiAlgebra,one_mul]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => proj (r i))
  · simp

theorem liftJet_diag (v : Space) :
    liftJet p (fun _ => liftVector v) = (p (fun _ => v) : ℂ) := by
  let c (b : Fin 3) : ℝ := v b
  have split : ∑ b, c b • jetAxis b = v := by
    ext j; simp [c,jetAxis,Pi.single_apply]
  have proj (b : Fin 3) : jetProj b (liftVector v) = (c b : ℂ) := by rfl
  have eq := p.map_sum (α := fun _ => Fin 3) (fun _ b => c b • jetAxis b)
  simp only [split] at eq
  rw [liftJet, _root_.sum_apply, eq, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [p.map_smul_univ (fun i => c (r i)) (fun i => jetAxis (r i))]
  simp only [_root_.smul_apply, compContinuousLinearMap_apply,
    mkPiAlgebra_apply, proj, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_prod]
  exact mul_comm _ _



def series (u : Space → ℝ) (x : Space) : FormalMultilinearSeries ℂ Vector3 ℂ :=
  fun n => liftJet ((n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n u x)

theorem bound {u : Space → ℝ} {x : Space} {R M : ℝ}
    (hu : HarmonicOnNhd u (ball x R)) (hm : ∀ y ∈ ball x R, ‖u y‖ ≤ M)
    (hr : 0 < R) (k : ℕ) : ‖series u x k‖ * (R/500)^k ≤ M := by
  have pm := (norm_nonneg _).trans (hm x (mem_ball_self hr))
  have est := hu.norm_iteratedFDeriv_le_of_norm_le hm hr k
  norm_num [Space] at est
  have power : (k:ℝ)^k/(k.factorial:ℝ) ≤ 3^k := by
    refine (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg k) k).trans ?_
    rw [show (k:ℝ) = k * (1:ℝ) by simp, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  calc
    _ ≤ 3^k * ‖(k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k u x‖ * (R/500)^k :=
      mul_le_mul_of_nonneg_right (liftJet_norm _) (by positivity)
    _ ≤ 3^k * ((k.factorial : ℝ)⁻¹ * ((48 * k / R)^k * M)) * (R/500)^k := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (k.factorial : ℝ)⁻¹)]
      gcongr
    _ = (144/500)^k * ((k:ℝ)^k/(k.factorial:ℝ)) * M := by
      rw [div_pow,mul_pow,div_pow,div_pow,show (144:ℝ) = 3 * 48 by norm_num, mul_pow]
      field_simp
    _ ≤ (144/500)^k * 3^k * M := by gcongr
    _ ≤ M := by rw [← mul_pow]; exact mul_le_of_le_one_left pm (pow_le_one₀ (by norm_num) (by norm_num))

end HarmonicLift
end Persist
end PlasmaLean.Circular.Construction.Flow
