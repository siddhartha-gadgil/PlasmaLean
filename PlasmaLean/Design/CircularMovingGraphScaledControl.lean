/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWorkDilation

/-! # Uniform growth estimates on intervals proportional to the device size -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric


open Frequency



open Stress Fields.CylAlgebra

open TraceProduct



open Fields.QSRank


namespace Dilation
variable {L : ℝ}


variable {K : Set Space} {n : ℕ} {j : Jet K n} {A B D E : Map3} {l : ℝ}
  (v : TraceVacuum l j A B D E) (H : Space → Space) (N M : Map3) (μ γ p q : ℝ)


theorem inertia_nonneg (L : ℝ) (u : MotionData) : 0 ≤ inertia v L u := by
  unfold inertia Load.energy
  exact add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)

/-- Energy and kinematic hypotheses on a given displacement history.
The argument of the motion is physical time. -/
structure History (L T E : ℝ) (u : ℝ → MotionData) (speed : ℝ → ℝ) : Prop where
  adm : ∀ t ∈ Icc 0 T, Admissible v H N M (u t)
  pos : ∀ t ∈ Icc 0 T, 0 ≤ speed t
  conservation : ∀ t ∈ Icc 0 T, speed t + work v H N M μ γ p q L (u t) = E
  cont : ContinuousOn (fun t => inertia v L (u t)) (Icc 0 T)
  diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s => inertia v L (u s)) t
  slope : ∀ t ∈ Ioo 0 T, deriv (fun s => inertia v L (u s)) t ≤
    2 * √(inertia v L (u t) * speed t)

def Control (Λ : ℝ) : Prop :=
  ∀ (γ L T E τ : ℝ), 0 ≤ γ → 0 < L → T ≤ L * τ →
  ∀ (u : ℝ → MotionData) (speed : ℝ → ℝ), History v H N M μ γ p q L T E u speed →
  ∀ t ∈ Icc 0 T, speed t + Λ / L^2 * inertia v L (u t) ≤
    Real.exp (2 * √Λ * τ) * (E + 2 * (Λ / L^2) * inertia v L (u 0))

theorem control {Λ : ℝ} (pΛ : 0 ≤ Λ) (a : Lower v H N M μ p q Λ) :
    Control v H N M μ p q Λ := by
  intro γ L T E τ pg pl len u speed h t ht
  have growth := pulse_growth (show 0 ≤ Λ / L^2 by positivity)
    (fun t _ => inertia_nonneg v L (u t)) h.pos h.conservation
    (fun s hs => scaled_lower v H N M μ γ p q a pl pg (h.adm s hs)) h.cont h.diff h.slope
  obtain ⟨x,y⟩ := growth t ht
  refine (x.trans y).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) ?_)
  · rw [Real.sqrt_div pΛ,Real.sqrt_sq pl.le,
      show 2 * (√Λ / L) * t = 2 * √Λ * (t/L) by ring]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ pl).mpr
      ((ht.2.trans len).trans_eq (mul_comm _ _))) (by positivity)
  · have hz := left_mem_Icc.mpr (ht.1.trans ht.2)
    exact le_trans (add_nonneg (h.pos 0 hz)
      (mul_nonneg (by positivity) (inertia_nonneg v L (u 0)))) (growth 0 hz).1

end Dilation
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
