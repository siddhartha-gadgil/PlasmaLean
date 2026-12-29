/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorCohomApprox

/-! # Slope and centering from one adjoint certificate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

namespace Predictor

variable {s A B Z b γ σ r T x y f k₀ k₁ D : ℝ} {Q w : Newton.Angular}

namespace Loss
variable (loss : Loss b γ σ) {d e : Data} (h : d.OnStrip b s A)
    (g : e.OnStrip b s B)
    (twist : ctrace Q) (room : σ < s) (a : StripFunction (s-σ) Z w)
    {c : ℂ} (defect : ∀ x y : ℝ, ‖Q (x,y) - reference b c w (x,y)‖ ≤ r)
include loss h twist room a defect

theorem estimate_anchor :
    |d.predicted b Q - d.estimate b w| ≤ r * (constant γ σ * A) := by
  have v := loss.approximate h twist room a c
  rw [v.1,add_sub_cancel_left]
  refine (Complex.abs_re_le_norm _).trans ?_
  have z : mean (fun _ => (0:ℂ)) = 0 := mean_const 0
  rw [← sub_zero (mean _),← z]
  refine Newton.mean_error v.2 continuous_const ?_
  intro x y
  unfold Data.error
  rw [sub_zero,norm_mul]
  exact mul_le_mul (defect x y)
    ((loss.first_column h.h room).bound _ (by simp [Newton.strip,sub_pos.mpr room]))
    (norm_nonneg _) ((norm_nonneg _).trans (defect x y))

include g

/-- The inputs involve only means against a candidate adjoint, a real
residual, and a secant bound on the uncorrected energy. No smooth
extension of the family in the transverse parameter is required. -/
theorem slope (lt : y < x)
    (bd : ∀ z ∈ Newton.strip s, ‖e.energy z-d.energy z‖ ≤ T*(x-y))
    (lo : (k₀ + r * (constant γ σ * T))*(x-y) ≤ e.estimate b w - d.estimate b w)
    (hi : e.estimate b w - d.estimate b w ≤ (k₁ - r * (constant γ σ * T))*(x-y)) :
    ∃ k ∈ Icc k₀ k₁, e.predicted b Q - d.predicted b Q = k*(x-y) := by
  have p := sub_pos.mpr lt
  have er := abs_le.mp (loss.estimate_error h g twist room a c defect bd)
  refine ⟨(e.predicted b Q - d.predicted b Q)/(x-y),⟨(le_div_iff₀ p).mpr ?_,
    (div_le_iff₀ p).mpr ?_⟩,(div_mul_cancel₀ _ p.ne').symm⟩
  · linarith only [lo,er.1]
  linarith only [hi,er.2]

theorem place (lt : y < x) (pd : 0 ≤ D) (pk : 0 < k₀)
    (bd : ∀ z ∈ Newton.strip s, ‖e.energy z-d.energy z‖ ≤ T*(x-y))
    (lo : (k₀ + r * (constant γ σ * T))*(x-y) ≤ e.estimate b w - d.estimate b w)
    (hi : e.estimate b w - d.estimate b w ≤ (k₁ - r * (constant γ σ * T))*(x-y))
    (fit : |d.estimate b w - f| + r * (constant γ σ * A) ≤ k₀ * D) :
    ∃ k ∈ Icc k₀ k₁, 0 < k ∧ e.predicted b Q - d.predicted b Q = k*(x-y) ∧
      |d.predicted b Q - f| ≤ k*D := by
  obtain ⟨k,hk,eq⟩ := loss.slope h g twist room a defect lt bd lo hi
  refine ⟨k,hk,pk.trans_le hk.1,eq,(abs_sub_le _ (d.estimate b w) _).trans ?_⟩
  rw [add_comm]
  exact (add_le_add le_rfl (loss.estimate_anchor h twist room a defect)).trans
    (fit.trans (mul_le_mul_of_nonneg_right hk.1 pd))

end Loss

end Predictor


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
