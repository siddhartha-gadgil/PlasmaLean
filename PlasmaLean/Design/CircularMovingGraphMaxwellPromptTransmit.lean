/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptChoose

/-! # Regularization preserves the limiting transverse profile -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open PolynomialField Vacuum Design.RationalStellarator Stress
open CoilControl.Newton Sheet
namespace Prompt

open MaxwellGroup.Kernel Bath.Burn.Rel.Flight.Species
variable {U : State} {B : Space → Space} {k : MaxwellGroup.Kernel} {h : ℝ}

theorem probe_close (u : ∀ᵐ x, U x = magnetic (B x)) (p : k.UnitAt h)
    {x b : Space} {ε : ℝ} (e : ∀ᵐ y, ‖x-y‖ < h → ‖B y - b‖ ≤ ε) :
    ‖probe k U x - b‖ ≤ ε := by
  have r : Integrable (fun y => k.f (x-y)) :=
    (k.smooth.continuous.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (k.compact.comp_homeomorph (Homeomorph.subLeft x))
  have j : (∫ y, k.f (x-y)) = 1 :=
    (integral_sub_left_eq_self k.f volume x).trans p.mass
  have i := readB.integrable_comp (k.observe_int U x)
  have c : (∫ y, k.f (x-y) • b) = b := by rw [integral_smul_const,j,one_smul]
  rw [probe,Kernel.observe,← readB.integral_comp_comm (k.observe_int U x)]
  nth_rw 1 [← c]
  rw [← integral_sub i (r.smul_const b)]
  refine (norm_integral_le_of_norm_le (r.mul_const ε) ?_).trans_eq ?_
  · filter_upwards [u,e] with y hy he
    rw [hy,map_smul,read_magnetic,← smul_sub,norm_smul,Real.norm_of_nonneg (p.pos _)]
    by_cases a : ‖x-y‖ < h
    · exact mul_le_mul_of_nonneg_left (he a) (p.pos _)
    simp [p.radius _ (le_of_not_gt a)]
  rw [integral_mul_const,j,one_mul]

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
