/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCellHazard
public import PlasmaLean.Design.CircularMovingGraphRelRadial

/-! # A smooth extension of the fuel depletion law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species
open scoped NNReal ENNReal
open Rel.Kernel Rel.Kernel.Local

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
namespace Column

namespace Fuel

variable {μ ν : Measure Space} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q : ℝ} {k : Space × Space → ℝ} {u v : ℝ → Space → ℝ}

def clock (t : ℝ) : ℝ := max 0 (min t 10)

theorem clock_mem (t : ℝ) : clock t ∈ Icc (0:ℝ) 10 :=
  ⟨le_max_left ..,max_le (by norm_num) (min_le_right ..)⟩

theorem clock_eq {t : ℝ} (h : t ∈ Icc (0:ℝ) 10) : clock t = t := by
  rw [clock,min_eq_left h.2,max_eq_right h.1]

/-- The time argument of the hazard is held at its endpoint beyond the
pulse, ensuring the primitive retains its prescribed first derivative there. -/
def fraction (ν : Measure Space) (q : ℝ) (k : Space × Space → ℝ)
    (v : ℝ → Space → ℝ) (t : ℝ) (x : Space) : ℝ :=
  exp (-(q/2) * ∫ s in (0:ℝ)..t, rate ν k (v ∘ clock) x s)

variable (d : Depletion μ ν q 10 k u v)
include d

theorem clock_data :
    (∀ y, Continuous (fun t => (v ∘ clock) t y)) ∧
    (∀ t, Measurable ((v ∘ clock) t)) ∧
    (∀ t y, ‖(v ∘ clock) t y‖ ≤ 1) := by
  refine ⟨?_,fun t => (d.dv _ (clock_mem t)).1,?_⟩
  · intro y
    have c : ContinuousOn (fun t => v t y) (Icc 0 10) :=
      fun t h => (d.loss₂ t h y).continuousAt.continuousWithinAt
    exact c.comp_continuous (show Continuous clock by unfold clock; fun_prop) clock_mem
  · intro t y
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg ((d.dv _ (clock_mem t)).2 _)]
    exact d.flip.upper (clock_mem t) y

theorem fraction_smooth (sk : ContDiff ℝ 1 k) (pk : HasCompactSupport k) :
    ContDiff ℝ 1 (Function.uncurry (fraction ν q k v)) := by
  obtain ⟨c,m,b⟩ := clock_data d
  exact (contDiff_const.mul (smooth ν sk pk c m b)).exp

theorem fraction_eq (ck : Continuous k) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) (x : Space) :
    fraction ν q k v t x = u t x := by
  obtain ⟨c,m,b⟩ := clock_data d
  have bk (p) : ‖k p‖ ≤ 16.9 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (d.range p).1]
    exact (d.range p).2
  have cr : Continuous (rate ν k (v ∘ clock) x) :=
    (rate_cont ν ck bk c m b).comp (continuous_const.prodMk continuous_id)
  have pos (s) (h : s ∈ Icc (0:ℝ) 10) : 0 < u s x :=
    (Real.exp_pos _).trans_le (d.lower h x)
  have dl (s) (h : s ∈ uIcc 0 t) : HasDerivAt (fun r => log (u r x))
      (-(q/2) * rate ν k (v ∘ clock) x s) s := by
    rw [uIcc_of_le ht.1] at h
    have hs : s ∈ Icc (0:ℝ) 10 := ⟨h.1,h.2.trans ht.2⟩
    have ne := (pos s hs).ne'
    have eq : rate ν k (v ∘ clock) x s = ∫ y, k (x,y) * v s y ∂ν := by
      simp only [rate,Function.comp_apply,clock_eq hs,smul_eq_mul,mul_comm]
    rw [eq]
    convert (d.loss₁ s hs x).log ne using 1
    field_simp
  have id := intervalIntegral.integral_eq_sub_of_hasDerivAt dl
    ((continuous_const.mul cr).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul,d.init₁,Real.log_one,sub_zero] at id
  rw [fraction,id,Real.exp_log (pos _ ht)]

end Fuel

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
