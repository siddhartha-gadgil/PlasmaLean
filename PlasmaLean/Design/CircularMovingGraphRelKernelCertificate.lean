/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelKernelBuilder

/-! # Complete integer certificate for the 2368 relativistic comparison panels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

/-- Six exact totals over the 1/32 keV comparison grid. -/
def integrated : Bosch.Totals :=
  ⟨8162760352620699329655,8327621905217634291226,
    814898353798907086726661065904596,461869110060781801981383287,
    1461127786567541123560862,1871007284873185709623606⟩

/-- Every individual panel check and all six sums are verified by the Lean kernel. -/
theorem covered : Segment 256 2624 integrated := by
  rel_kernel_cert 256 2624

/-- An explicit uniform strict margin for the entire step function. -/
theorem step_peak (x : ℝ) : step upper x ≤ 16.8999999999 := by
  by_cases r : x ∈ Ico (8:ℝ) 82
  · obtain ⟨j,hj,b⟩ := panel_cover r
    obtain ⟨_,_,ok,_⟩ := covered
    rw [step_eq upper hj b]
    exact check_peak hj (ok j hj)
  · rw [step_off upper r]
    norm_num

/-- All exact upper samples satisfy the prescribed peak limit. -/
theorem peak (j : ℕ) (g : j ∈ grid) : upper j ≤ 16.9 := by
  obtain ⟨_,_,ok,_⟩ := covered
  obtain ⟨_,u,b,_⟩ := check_sound g (ok j g)
  exact u.trans b

/-- Uniform pointwise bound for the relativistic law, with no numerical hypothesis. -/
theorem physical_bound {c θ : ℝ} (hc : c ∈ Icc 52000 52002) (ht : 0 < θ) :
    Measurable (kernel c θ) ∧ ∀ z, kernel c θ z ∈ Icc (0:ℝ) 16.9 :=
  ⟨kernel_measurable c θ,kernel_bound hc ht peak⟩

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
