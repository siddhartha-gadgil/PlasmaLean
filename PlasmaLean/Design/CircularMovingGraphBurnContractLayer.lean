/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnContractLimits

/-! # Velocity moments for a homogeneous core and pressure shell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn.Operating

open MeasureTheory Set Bath.Burn PlasmaLean.Contract
open scoped NNReal

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}
  {K : X → ℝ} {J : Y → ℝ} {H : X × Y → ℝ} {x : ℝ → State}

def temperatures (μ : Measure X) (ν : Measure Y) (K : X → ℝ) (J : Y → ℝ)
    (u : ℝ → X → ℝ) (v : ℝ → Y → ℝ) (x : ℝ → State) : PulseSpecies → ℝ → ℝ
  | .deuterium => fun t => 2/3 * ((∫ z, K z * u t z ∂μ) / (∫ z, u t z ∂μ))
  | .tritium => fun t => 2/3 * ((∫ z, J z * v t z ∂ν) / (∫ z, v t z ∂ν))
  | .electron => fun t => 2*(x t).u/3

omit [IsProbabilityMeasure ν] in
private theorem ion_max {t} (d : Depletion μ ν q 10 k u v) (f : Launch μ K)
    (ht : t ∈ I) (lo : 0.8645 < ∫ z, u t z ∂μ) :
    2/3 * ((∫ z, K z * u t z ∂μ) / (∫ z, u t z ∂μ)) ≤ 22 := by
  have h : (∫ z, K z * u t z ∂μ) ≤ 22.5 :=
    (integral_mono_of_nonneg (ae_of_all _ fun z =>
      mul_nonneg (f.window z).1 ((d.du t ht).2 z)) f.integrable (ae_of_all _ fun z =>
        mul_le_of_le_one_right (f.window z).1 (d.upper ht z))).trans_eq f.mean
  rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < ∫ z, u t z ∂μ)]
  linarith

/-- Realize the layer from the measured velocity profiles. The energy includes
the slow ash and excludes all fast helium, in keV per initial electron. -/
theorem layer_of_cell (c : Cell μ ν q 10 k u v K J H x) :
    ∃ l : Layer, l.x = x ∧ l.temp = temperatures μ ν K J u v x := by
  obtain ⟨p,r,b,_,_⟩ := c.performance (by norm_num)
  have cb : ContinuousOn (fun t => (x t).b) I :=
    fun t ht => (p.rates t ht).burn.continuousAt.continuousWithinAt
  have cf : ContinuousOn (fun t => (x t).fast) I :=
    fun t ht => (p.rates t ht).fast.continuousAt.continuousWithinAt
  have ca : ContinuousOn (fun t => (x t).ash) I :=
    fun t ht => (p.rates t ht).ash.continuousAt.continuousWithinAt
  have cw : ContinuousOn (fun t => (x t).WF) I :=
    fun t ht => (p.rates t ht).stock.continuousAt.continuousWithinAt
  have ce : ContinuousOn (fun t => (x t).e) I :=
    fun t ht => ((p.rates t ht).exhaust (p.bounds t ht)).1.continuousAt.continuousWithinAt
  have cwe : ContinuousOn (fun t => (x t).WE) I :=
    fun t ht => ((p.rates t ht).exhaust (p.bounds t ht)).2.continuousAt.continuousWithinAt
  have cu : ContinuousOn (fun t => (x t).u) I :=
    cwe.div ce (fun t ht => by linarith [(p.bounds t ht).numbers.2.1])
  have cn : ContinuousOn (fun t => (x t).N) I := continuousOn_const.congr c.scale
  have cr : ContinuousOn (fun t => (x t).B) I := by
    unfold State.B State.ion State.fuel
    fun_prop
  have cg : ContinuousOn (fun t => (x t).G) I := by
    unfold State.G State.D State.J
    fun_prop
  have cy : ContinuousOn (fun t => (x t).Y) I :=
    (c.d.continuous_spent c.daughter (B:=3900) fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(c.birth z).1] : 0 ≤ H z)]
      exact (c.birth z).2).congr c.alpha
  refine ⟨⟨x,p,temperatures μ ν K J u v x,?_,cr,?_,b⟩,rfl,rfl⟩
  · intro i t ht
    obtain ⟨du,dv,tu,tv,te,_⟩ := r t ht
    cases i
    · exact ⟨by unfold temperatures; linarith, ion_max c.d c.first ht du⟩
    · exact ⟨by unfold temperatures; linarith, ion_max c.d.flip c.second ht dv⟩
    · unfold temperatures
      constructor <;> linarith [(p.bounds t ht).temp.2.1]
  · have co : ContinuousOn (fun t => (x t).Y + (x t).e/2 - (x t).B - (x t).G) I := by
      fun_prop
    apply co.congr
    intro t _
    unfold State.C State.H
    ring

end PlasmaLean.Circular.Construction.Flow.Persist.Burn.Operating
