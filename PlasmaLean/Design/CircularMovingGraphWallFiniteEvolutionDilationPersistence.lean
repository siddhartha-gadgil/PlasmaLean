/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDilationRates

/-! # Persistence of the motion and a uniform lower bound on kinetic energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths}

namespace Interior

variable {P : ℝ → Space ≃ₜ Space} {Ω : Set Space} {B : Space → Space} {a : ℝ} {I' : Set ℝ}

variable {x : Space} {r : ℝ}

theorem RateBounds.dilate (b : RateBounds P I x r) (ha : a ≠ 0)
    (inc : MapsTo (fun t => a*t) I' I) : RateBounds (Evolution.dilate a P) I' x r := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [velocity_dilate,mul_zero,Pi.smul_apply]
    exact smul_ne_zero ha b.moving
  · rw [velocity_dilate,mul_zero,div_const_smul]
    exact mul_ne_zero ha b.compressing
  · intro t ht y hy
    rw [velocity_dilate,velocity_dilate,mul_zero,Pi.smul_apply,Pi.smul_apply,
      norm_smul,norm_smul,Real.norm_eq_abs,mul_div_assoc]
    exact mul_lt_mul_of_pos_left (b.speed _ (inc ht) y hy) (abs_pos.mpr ha)
  · intro t ht s hs h y hy
    have z := b.travel _ (inc ht) _ (inc hs) (mul_right_injective₀ ha |>.ne h) y hy
    rw [← mul_sub,abs_mul] at z
    rw [velocity_dilate,mul_zero,Pi.smul_apply,norm_smul,Real.norm_eq_abs,
      mul_div_assoc,← mul_assoc,mul_comm |t-s|]
    exact z
  · intro t ht s hs h y hy
    have z := b.relative _ (inc ht) _ (inc hs) (mul_right_injective₀ ha |>.ne h) y hy
    rw [← mul_sub,abs_mul] at z
    rw [velocity_dilate,mul_zero,div_const_smul,abs_mul,
      mul_div_assoc,← mul_assoc,mul_comm |t-s|]
    exact z

/-- One positive kinetic floor, expressed entirely in the original
reference variables. -/
def kineticFloor (P : ℝ → Space ≃ₜ Space) (μ ρ : ℝ) (x : Space) (r : ℝ) :=
  volume.real (ball x r) * (μ*ρ*(‖Material.velocity P 0 x‖/2)^2)

theorem RateBounds.floor_pos (b : RateBounds P I x r) (pr : 0 < r)
    (pm : 0 < μ) (pw : 0 < ρ) : 0 < kineticFloor P μ ρ x r := by
  have p : 0 < volume (ball x r) := isOpen_ball.measure_pos volume ⟨x,mem_ball_self pr⟩
  exact mul_pos (ENNReal.toReal_pos p.ne' measure_ball_lt_top.ne)
    (mul_pos (mul_pos pm pw) (sq_pos_of_pos (half_pos (norm_pos_iff.mpr b.moving))))

theorem RateBounds.floor_le (b : RateBounds P I x r) (c : Regular P)
    (cp : IsCompact (closure D)) (inc : ball x r ⊆ D) (pm : 0 ≤ μ) (pw : 0 ≤ ρ)
    (ht : t ∈ I) : kineticFloor P μ ρ x r ≤ kinetic D P μ ρ t := by
  have i := kinetic_integrable cp c μ ρ t
  have k : IntegrableOn (fun _ : Space => μ*ρ*(‖Material.velocity P 0 x‖/2)^2)
      (ball x r) volume := integrableOn_const measure_ball_lt_top.ne
  have h := setIntegral_mono_on k (i.mono_set inc) measurableSet_ball
    (fun y hy => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) zero_le_two) (b.speed t ht y hy).le 2)
      (mul_nonneg pm pw))
  rw [setIntegral_const,smul_eq_mul] at h
  exact h.trans (setIntegral_mono_set i
    (Eventually.of_forall fun _ => mul_nonneg (mul_nonneg pm pw) (sq_nonneg _))
    (Eventually.of_forall fun _ => @inc _))

end Interior

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
