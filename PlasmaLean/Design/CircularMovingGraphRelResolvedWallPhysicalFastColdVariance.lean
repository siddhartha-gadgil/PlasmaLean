/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdMeters

/-! # Bounding the fraction derivative through the smaller side -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual

variable {t : ℝ} {O : Set Space} {g : ℝ → ℝ}

/-- The quadratic logarithmic loss costs only a square root of the
fraction, on either side of the prescribed interface. -/
theorem half_log (h : t ∈ Ioc (0:ℝ) 1) :
    2*(3.1 - Real.log t)^2 * t ≤ 21 * Real.sqrt t := by
  have p := h.1
  have l := Real.log_nonpos p.le h.2
  have b : 2*(3.1 - Real.log t)^2 ≤ 21 * Real.exp (-(Real.log t / 2)) := by
    have d := Real.sum_le_exp_of_nonneg
      (show 0 ≤ -(Real.log t / 2) from by linarith) 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at d
    linarith only [d,sq_nonneg (Real.log t + 1.52)]
  refine (mul_le_mul_of_nonneg_right b p.le).trans_eq ?_
  have i : Real.exp (Real.log t / 2) = Real.sqrt t := by
    have j := Real.exp_pos (Real.log t / 2)
    rw [← Real.sqrt_sq j.le,← Real.exp_natCast_mul]
    push_cast
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.exp_log p]
  rw [Real.exp_neg,i,mul_assoc,inv_mul_eq_div]
  congr 1
  rw [div_eq_iff (Real.sqrt_pos.mpr p).ne',
    Real.mul_self_sqrt p.le]

theorem grad_half (b : Bornology.IsBounded O) (p : 0 < r) (z : Space) :
    r * ‖gradient (fraction r O) z‖ ≤ 21 * Real.sqrt (fraction r O z) := by
  let t := fraction r O z
  have d : t ∈ Icc (0:ℝ) 1 := Mollifier.range p _ _
  rcases d.1.eq_or_lt with e|e
  · have y : IsLocalMin (fraction r O) z :=
      (show IsMinOn (fraction r O) univ z from
        fun x _ => e.ge.trans (Mollifier.range p _ x).1).isLocalMin univ_mem
    rw [gradient,y.fderiv_eq_zero,map_zero,norm_zero,mul_zero]
    positivity
  have l := Real.log_nonpos d.1 d.2
  refine (gradient_mass b p (A:=3.1 - Real.log t) (by linarith) le_rfl ?_).trans
    (half_log ⟨e,d.2⟩)
  refine (mul_le_mul_of_nonneg_right upper_le_exp (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,show (3.1:ℝ) + -(3.1-Real.log t) = Real.log t from by ring,
    Real.exp_log e]

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
