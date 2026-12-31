/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSource

/-! # Smooth high tail as a bounded observation of the pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

def observe (P : ℝ) : Species.Probe :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => (cut P z : ℂ)) (Complex.continuous_ofReal.comp (cut_cont P)) 1
    (fun z => by rw [Complex.norm_real,Real.norm_of_nonneg (cut_mem P z).1]; exact (cut_mem P z).2)

def stock (P : ℝ) : Total →L[ℝ] ℝ :=
  Complex.reCLM.comp (Species.probe (observe P))

theorem real_probe (w : Species.Probe) (v : Phase → ℝ)
    (h : ∀ z, w z = (v z : ℂ)) (x : Total) :
    (Species.probe w x).re = ∫ z, v z * x z ∂ν := by
  rw [Species.probe_apply]
  have e (z : Phase) : x z • w z = ((v z * x z : ℝ) : ℂ) := by
    rw [h,Complex.real_smul,Complex.ofReal_mul,mul_comm]
  simp_rw [e]
  rw [integral_complex_ofReal,Complex.ofReal_re]

theorem stock_eq (P : ℝ) (x : Total) :
    stock P x = ∫ z, cut P z * x z ∂ν :=
  real_probe (observe P) (cut P) (fun _ => rfl) x

theorem stock_pos (P : ℝ) {x : Total} (p : ∀ᵐ z ∂ν, 0 ≤ x z) :
    stock P x = moment P x := by
  rw [stock_eq]
  apply integral_congr_ae
  filter_upwards [p] with z h
  rw [Real.norm_of_nonneg h]

theorem stock_le (P : ℝ) (x : Total) : stock P x ≤ moment P x := by
  rw [stock_eq]
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (moment_int P x)
  filter_upwards with z
  rw [norm_mul,Real.norm_of_nonneg (cut_mem P z).1]

theorem stock_jump (P : ℝ) {n : Fin 6 → ℝ → ℝ} (h : ∀ i, Measurable (n i))
    (δ : ℝ) (x : Total) :
    stock P ((multi h δ).generator 1 δ x) = 0 := by
  have e (k : Turn) : stock P ((multi h δ).pull 1 k x) = stock P x := by
    rw [stock_eq,stock_eq]
    have c := (multi h δ).mp k
    have j : Measurable (fun z => cut P z * x z) :=
      (cut_cont P).measurable.mul (Lp.stronglyMeasurable x).measurable
    refine Eq.trans ?_ ((integral_map c.measurable.aemeasurable j.aestronglyMeasurable).symm.trans
      (by rw [c.map_eq]))
    apply integral_congr_ae
    filter_upwards [(multi h δ).pull_ae 1 k x] with z q
    have u : ‖((multi h δ).phase k z).2.2‖ = ‖z.2.2‖ :=
      (turnLinear (angularStep (n z.2.1 ‖z.2.2‖) δ) k).norm_map _
    rw [q,Function.comp_apply,cut,cut,u]
  simp [Law.generator,Law.mix_apply,map_sum,e,Turn,Fintype.card_prod]

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
