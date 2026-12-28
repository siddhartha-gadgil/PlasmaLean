/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEulerHellinger

import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
/-! # From the Hellinger estimate to a bound for the total density error -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear


namespace Euler
variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {r : α → ℝ} {p γ : ℝ}

omit [IsFiniteMeasure ν] in
private theorem sqrt_mem (ir : Integrable r ν) (nr : 0 ≤ᵐ[ν] r) :
    MemLp (fun x => √(r x)) 2 ν := by
  refine (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable ir.aestronglyMeasurable)).mpr ?_
  exact ir.congr (nr.mono (fun _ hx => (Real.sq_sqrt hx).symm))

theorem hellinger (pp : 0 ≤ p) (g : 1 < γ)
    (ir : Integrable r ν) (nr : 0 ≤ᵐ[ν] r)
    (ih : Integrable (fun x => heat p γ 1 (r x)) ν) :
    2*p*(∫ x, (√(r x)-1)^2 ∂ν) ≤ ∫ x, heat p γ 1 (r x) ∂ν := by
  have z : MemLp (fun x => √(r x)-1) 2 ν :=
    (sqrt_mem ir nr).sub (memLp_const (1:ℝ))
  rw [← integral_const_mul]
  exact integral_mono_ae (z.integrable_sq.const_mul _) ih
    (nr.mono (fun _ h => heat_hellinger pp g h))

/-- Cauchy-Schwarz with the exact complementary square. This version
accommodates a density whose mass differs from the volume. -/
theorem variation (ir : Integrable r ν) (nr : 0 ≤ᵐ[ν] r) :
    (∫ x, |r x - 1| ∂ν)^2 + (∫ x, (√(r x)-1)^2 ∂ν)^2 ≤
      (∫ x, (√(r x)-1)^2 ∂ν) * (2*((∫ x, r x ∂ν) + ν.real univ)) := by
  have b := sqrt_mem ir nr
  have u : MemLp (fun x => √(r x)-1) 2 ν := b.sub (memLp_const (1:ℝ))
  have v : MemLp (fun x => √(r x)+1) 2 ν := b.add (memLp_const (1:ℝ))
  have f : MemLp (fun x => |√(r x)-1|) 2 ν := u.abs
  have k := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq f v
  have z : (∫ x, |r x-1| ∂ν) = ∫ x, |√(r x)-1| * (√(r x)+1) ∂ν := by
    apply integral_congr_ae
    filter_upwards [nr] with x h
    have hr : 0 ≤ r x := h
    rw [← abs_of_nonneg (show 0 ≤ √(r x)+1 by positivity),← abs_mul,
      mul_comm,← sq_sub_sq,Real.sq_sqrt hr,one_pow]
  have w : (∫ x, (√(r x)+1)^2 ∂ν) + (∫ x, (√(r x)-1)^2 ∂ν) =
      2*((∫ x, r x ∂ν) + ν.real univ) := by
    have j : (∫ _ : α, (1:ℝ) ∂ν) = ν.real univ := by rw [integral_const,smul_eq_mul,mul_one]
    rw [← integral_add v.integrable_sq u.integrable_sq,← j,
      ← integral_add ir (integrable_const _),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [nr] with x hx
    nlinarith only [Real.sq_sqrt (show 0 ≤ r x from hx)]
  simp only [sq_abs] at k
  rw [z,← w,mul_add,← sq]
  exact add_le_add k le_rfl

theorem pinsker (pp : 0 ≤ p) (g : 1 < γ)
    (ir : Integrable r ν) (nr : 0 ≤ᵐ[ν] r)
    (ih : Integrable (fun x => heat p γ 1 (r x)) ν) :
    p*(∫ x, |r x - 1| ∂ν)^2 ≤
      ((∫ x, r x ∂ν) + ν.real univ) * ∫ x, heat p γ 1 (r x) ∂ν := by
  have h := hellinger pp g ir nr ih
  have v := (le_add_of_nonneg_right (sq_nonneg _)).trans (variation ir nr)
  have t : 0 ≤ (∫ x, r x ∂ν) + ν.real univ :=
    add_nonneg (integral_nonneg_of_ae nr) measureReal_nonneg
  refine (mul_le_mul_of_nonneg_left v pp).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h t)
  exact le_of_eq (by ring)

end Euler

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
