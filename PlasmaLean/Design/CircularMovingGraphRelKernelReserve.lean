/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelHazardRate
public import PlasmaLean.Design.CircularMovingGraphRelLaunchBudget
public import PlasmaLean.Design.CircularMovingGraphRelReservePower

/-! # All-prefix deposition for calibrated relativistic depletion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

variable {θ c : ℝ}

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {q t : ℝ} {u v : ℝ → Space → ℝ}
   (hc : c ∈ Icc 52000 52002) (ht : θ ∈ Icc (15:ℝ) 15.01)
   (d : Depletion (law ht) (law ht) q 10 (kernel c θ) u v)

include hc ht d in
/-- Any kinetic stock driven by the calibrated event law retains the
required excess energy on every prefix of the pulse. -/
theorem K4 {W : ℝ → ℝ} (init : W 0 = 0)
    (ode : ∀ r ∈ Icc 0 10, HasDerivAt W
      (spent (law ht) (law ht) q (kernel c θ) u v (H θ) r - 3*W r) r)
    (h : t ∈ Icc 0 10) :
    0.0111*t ≤ 3500*(∫ r in (0:ℝ)..t, eventRate (law ht) (law ht) q (kernel c θ) u v r) -
      ∫ r in (0:ℝ)..t, 3*W r := by
  obtain ⟨m,l⟩ := alpha_budget hc ht
  exact prefix_reserve d (H_measurable θ) (H_range θ) m (c := pivot θ)
    (l.trans (mul_le_mul_of_nonneg_right (by norm_num)
      (by linarith only [lower_mean hc ht]))) (hazard_lt hc ht d).le init ode h

end Kernel
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
