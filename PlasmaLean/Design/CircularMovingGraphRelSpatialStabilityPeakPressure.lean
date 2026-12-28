/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakRigidBound

/-! # A reference current-sheet bound independent of the winding amplitude -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric

open JetData

open PlasmaLean.Circular.Construction.Flow Persist
open scoped RealInnerProductSpace

namespace MetricSheet

variable {t m M β x y δ B : ℝ} {K Y : Map3} {S : MetricSheet t m M β}


def currentPrice (δ B m M μ τ Q : ℝ) :=
  √(2*(μ*Q)) + speedCost δ B m M * (τ*μ/(2*π))

theorem controlled_pressure (eq : S.g = induced K Y) (seed : MarkedSeed K Y x β)
    (r : S.g.RealBounds S.F δ B) (pd : 0 < δ) (pb : 0 < B) (ht : t ∈ Icc (0:ℝ) 1)
    (pm : 0 < m) (pM : 0 < M) (h : Setup.ControlledTilt S.relative y x β)
    {L μ τ Q : ℝ} (pl : 0 < L) (pu : 0 < μ) (scale : L^2*t = μ*Q)
    (current : |L*(2*π*β)/μ| ≤ τ)
    {s w t' : ℝ} (tr : WindingTrace K Y t' w s 0) (ps : 0 < s)
    (scale' : L^2*t' = μ*Q) (z : ℝ × ℝ) :
    ‖L • tr.X z - L • Y z‖ ≤ currentPrice δ B m M μ τ Q := by
  have e : t' = t := mul_left_cancel₀ (sq_pos_of_pos pl).ne' (scale'.trans scale.symm)
  subst t'
  have cur : L*|β| ≤ τ*μ/(2*π) := by
    rw [abs_div,abs_mul,abs_mul,abs_of_pos pl,abs_of_pos two_pi_pos,abs_of_pos pu,
      div_le_iff₀ pu] at current
    rw [le_div_iff₀ two_pi_pos]
    exact (show L*|β| * (2*π) = L*(2*π*|β|) by ring).trans_le current
  have b : 0 ≤ speedCost δ B m M := by unfold speedCost; positivity
  have sq : L*√(2*t) = √(2*(μ*Q)) := by
    rw [← Real.sqrt_sq pl.le,← Real.sqrt_mul (sq_nonneg L)]
    congr 1
    rw [mul_left_comm,scale]
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos pl]
  refine (mul_le_mul_of_nonneg_left
    (controlled_trace eq seed r pd pb ht h tr ps z) pl.le).trans ?_
  rw [mul_add,sq,mul_left_comm L]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left cur b)

end MetricSheet

end PlasmaLean.Circular.CoilControl.Newton
