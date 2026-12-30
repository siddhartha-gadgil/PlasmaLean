/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalFlux

/-! # Monotonicity of the actual pressure-weighted birth power -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract Fields Real
open scoped NNReal RealInnerProductSpace
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

namespace Kernel.Zone

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

theorem pressure_antitone : AntitoneOn z.control.r.pressure (Icc 0 10) := by
  let F := hαU a.θ isotropic Subtype.val
  have b (p : Space × Space) (k : kernel c a.θ p ≠ 0) : F p ∈ Icc (0:ℝ) 3900 := by
    have e := hαU_bounds (by linarith only [a.ht.1] : 0 < a.θ) k
      measurable_subtypeVal isotropic_unit isotropic_center
    exact ⟨by linarith only [e.1,(H_range a.θ p).1],e.2.trans (H_range a.θ p).2⟩
  have l (p) (k : kernel c a.θ p ≠ 0) : ‖F p‖ ≤ 3900 := by
    rw [Real.norm_of_nonneg (b p k).1]
    exact (b p k).2
  have i {s : ℝ} (g : s ∈ Icc 0 10) :=
    power_int z.d (hαU_measurable a.θ isotropic measurable_subtypeVal) l g
  intro s hs u hu su
  refine mul_le_mul_of_nonneg_left (integral_mono (i hu) (i hs) ?_)
    (show 0 ≤ 0.01*N/4 by linarith only [z.density_positive])
  intro p
  by_cases k : kernel c a.θ p = 0
  · simp [k]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left (survival_anti z.d p.1 hs hu su)
       (z.d.range _).1) (survival_anti z.d.flip p.2 hs hu su) ((z.d.dv u hu).2 p.2)
       (mul_nonneg (z.d.range _).1 ((z.d.du s hs).2 p.1))) (b p k).1

theorem pressure_lag (h : t ∈ Icc 0 10) :
    z.control.r.pressure t - 3*z.s.weight t ≤ 23.43*N * exp (-(3*t)) := by
  have j := stock_comparison (W := z.s.weight) (Y := z.control.r.pressure)
    (a:=z.control.r.pressure t) (by norm_num : (0:ℝ) < 3) z.s.zw h.1
    (fun _ hs => z.s.dw _ (Icc_subset_Icc_right h.2 hs))
    (fun _ hs => z.pressure_antitone (Icc_subset_Icc_right h.2 hs) h hs.2)
  linarith only [j,mul_le_mul_of_nonneg_right (z.pressure_scaled h) (Real.exp_pos (-(3*t))).le]

end Kernel.Zone

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
