/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltInterval

/-! # Pointwise control at the meridian centre -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

variable {y : ℕ → ℝ → ℝ → ℝ} {r : ℝ}

theorem Chain.center (c : Chain y) (p : r ∈ Ioo (0:ℝ) 1) (j k : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ n t, 0 ≤ t → |rescaled y r j k n t 0| ≤ C := by
  let d : ℝ := 2*((k:ℝ)+2)
  have pd : 0 ≤ d := by unfold d; positivity
  obtain ⟨A,pa,a⟩ := c.controlled_integral p j k (k+1) (by omega) pd
  obtain ⟨B,pb,b⟩ := c.controlled_integral p j (k+1) (k+2) (by omega) (D:=1) zero_le_one
  refine ⟨A+B,by positivity,?_⟩
  intro n t ht
  let w := weight (k+1)
  let v := fun z : ℝ => -d*z*(1-z^2)^(k+1)
  have cw := weight_cont (k+1)
  have cv : Continuous v := by unfold v; fun_prop
  have hw (z : ℝ) : HasDerivAt w (v z) z := by
    convert (((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_pow 2 z)).pow (k+1+1)) using 1
    · rfl
    simp only [v,d,Nat.succ_sub_one,Pi.sub_apply]
    push_cast
    ring
  have eq := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun z _ => hw z) (fun z _ => c.rescaled_z r j k n t z)
    (cv.intervalIntegrable (-1) 0) ((c.rescaled_cont r j (k+1) n t).intervalIntegrable _ _)

  have i : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have o : (0:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have j₀ (z : ℝ) (hz : z ∈ uIcc (-1:ℝ) 0) : |z| ≤ 1 := by
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)] at hz
    exact abs_le.mpr ⟨hz.1,hz.2.trans zero_le_one⟩
  have l := a n t ht _ i _ o v cv (by
    intro z hz
    have u : 0 ≤ 1-z^2 := by nlinarith [(abs_le.mp (j₀ z hz)).1,(abs_le.mp (j₀ z hz)).2]
    unfold v
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg pd,abs_of_nonneg (pow_nonneg u _)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right pd (j₀ z hz)) (by positivity))
  have m := b n t ht _ i _ o w cw (by
    intro z hz
    rw [one_mul,abs_of_nonneg (weight_pos _ (abs_le.mp (j₀ z hz)))]
    exact le_rfl)
  rw [show w 0 = 1 by simp [w,weight],show w (-1) = 0 by norm_num [w,weight],
    one_mul,zero_mul,sub_zero] at eq
  exact abs_le.mpr (by constructor <;> linarith only [eq,(abs_le.mp l).1,(abs_le.mp l).2,
    (abs_le.mp m).1,(abs_le.mp m).2])

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
