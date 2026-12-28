/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelHeatPassive

/-! # The local heat equation and finite total capacity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval

open Pulse PhaseData Spatial Cuts
open PlasmaLean.Contract

namespace Distributed

variable {D : Set Space} {B s t : ℝ} {q : ℝ → Space → ℝ}

variable {C Δ : ℝ} {θ : ℝ → Space → ℝ}

/-- Each reservoir solves the uncoupled heat equation with no conductive
or radiative leakage. The derivative is only asserted almost everywhere. -/
theorem Source.heat_equation (h : Source D B q) (p : 0 < C) (z : Space) :
    AbsolutelyContinuousOnInterval (fun t => temperature D q C t z) 0 10 ∧
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 10),
      HasDerivAt (fun t => temperature D q C t z) (intake D q t z / C) t ∧
      capacity D C z * deriv (fun t => temperature D q C t z) t = intake D q t z := by
  have a := h.time z 0 10
  constructor
  · have k : AbsolutelyContinuousOnInterval (fun _ : ℝ => (300:ℝ)) 0 10 :=
      ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const
    have j := a.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    apply (k.add (j.const_mul C⁻¹)).congr
    intro t _
    simp only [temperature,gain,Pi.add_apply,div_eq_mul_inv,mul_comm]
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae a.ae_hasDerivAt_integral] with t ht j
  have i : t ∈ uIcc (0:ℝ) 10 := by rwa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 10)]
  have d : HasDerivAt (fun s => temperature D q C s z) (intake D q t z / C) t :=
    ((j i 0 left_mem_uIcc).div_const C).const_add 300
  refine ⟨d,?_⟩
  rw [d.deriv,capacity]
  by_cases hz : z ∈ D
  · rw [indicator_of_mem hz,mul_div_cancel₀ _ p.ne']
  rw [indicator_of_notMem hz,zero_mul,intake,indicator_of_notMem hz]

/-- Exact installed heat capacity. Its spatial integral is finite at each size. -/
theorem Source.total_capacity (C : ℝ) (h : Source D B q) :
    (∫ z, capacity D C z) = volume.real D * C := by
  rw [capacity,integral_indicator h.compact.measurableSet,setIntegral_const,smul_eq_mul]

/-- Total stored energy is bounded by the installed heat capacity times the
prescribed temperature rise and equals the entire time integral of input. -/
theorem Passive.total (a : Passive D q C Δ θ) (h : Source D B q) (ht : t ∈ Icc (0:ℝ) 10) :
    Integrable (excess D C θ t) ∧
    (∫ z, excess D C θ t z) = (∫ r in (0:ℝ)..t, ∫ z, q r z) ∧
    (∫ z, excess D C θ t z) ∈ Icc 0 (volume.real D * C * Δ) := by
  have e : excess D C θ t = gain D q t := funext (a.balance t)
  have i := (h.spatial_balance ht).1
  rw [e]
  refine ⟨i,(h.spatial_balance ht).2,integral_nonneg (fun z => (h.gain_bound ht z).1),?_⟩
  rw [← h.total_capacity C,← integral_mul_const]
  apply integral_mono i (a.finite.mul_const Δ)
  intro z
  rw [← a.balance t z,excess]
  apply mul_le_mul_of_nonneg_left
  · linarith only [(a.safe t ht z).2]
  exact indicator_nonneg (fun _ _ => a.positive.le) _

end Distributed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
