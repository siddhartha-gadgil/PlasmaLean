/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTransportFirst
public import PlasmaLean.Design.CircularTransportDerivative

/-! # Solving the winding equation with a period correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace Sources.Valid
variable {p : Scale} {b : Sources} (h : b.Valid p)
include h

theorem va : StripFunction (p.s-p.σ) (p.slope p.first) (b.va p.ω) :=
  strip_partial h.energy.1 (fun z hz => (h.energy.2.2.2 z hz).2)

theorem raw : StripFunction (p.s-p.σ) p.raw (b.raw p.ω) :=
  (h.T.restrict (sub_le_self _ p.hs.le)).plus
    ((h.Q.restrict (sub_le_self _ p.hs.le)).times h.va)

theorem beta : ‖b.beta p.ω‖ ≤ p.beta := by
  rw [Sources.beta,norm_div,norm_neg]
  exact (div_le_div_of_nonneg_right (mean_bound (sub_pos.mpr p.mid) h.raw)
    (norm_nonneg _)).trans (div_le_div_of_nonneg_left p.raw_nn p.hm h.twist)

theorem kappa : ‖b.kappa p.ω‖ ≤ p.e + |p.ω| *p.beta := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg]
    exact mean_bound p.pos h.E
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h.beta (abs_nonneg _)

theorem second : StripFunction (p.s-p.σ) p.second (b.second p.ω) :=
  h.raw.plus ((StripFunction.scalar h.beta).times (h.Q.restrict (sub_le_self _ p.hs.le)))

theorem second_zero : mean (b.second p.ω) = 0 := by
  unfold Sources.second
  rw [mean_add (h.raw.trace (sub_pos.mpr p.mid))
    (continuous_const.mul (h.Q.trace p.pos)),mean_mul,Sources.beta,div_mul_cancel₀ _ h.ne,
    add_neg_cancel]

theorem winding :
    StripFunction (p.s-p.σ-p.σ) (p.value p.second) (b.xi p.ω) ∧ mean (b.xi p.ω) = 0 ∧
      (RealTrace (b.second p.ω) → RealTrace (b.xi p.ω)) ∧
      ∀ z ∈ strip (p.s-p.σ-p.σ), fderiv ℂ (b.xi p.ω) z ((p.ω:ℂ),1) = b.second p.ω z ∧
        ‖fderiv ℂ (b.xi p.ω) z‖ ≤ p.slope p.second :=
  cohomology p.hp p.hg p.hw p.second_nn h.second h.second_zero p.hs p.hu p.inner

end Sources.Valid

end PlasmaLean.Circular.CoilControl.Newton
