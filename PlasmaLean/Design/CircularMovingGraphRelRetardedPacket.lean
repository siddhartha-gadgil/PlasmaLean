/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedMix
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffScalar

/-! # Transferring the regularizer to the final test -/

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


abbrev Pair := ℝ × Space

def packet (m q : Fin 6 → ℝ) (f : Total) (z : Phase) : Pair :=
  (f z * q z.2.1,readE (Species.weighted m q f z))

variable (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (k : MaxwellGroup.Kernel)
include pm

theorem packet_int (f : Total) : Integrable (packet m q f) ν := by
  have i : Integrable (fun z : Phase => f z * q z.2.1) ν := by
    refine ((L1.integrable_coeFn f).norm.mul_const ‖q‖).mono'
      ((Lp.aestronglyMeasurable f).mul (((continuous_of_discreteTopology : Continuous q).comp
        (continuous_fst.comp continuous_snd)).aestronglyMeasurable)) ?_
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
  exact i.prodMk (readE.integrable_comp (weighted_int m q pm f))

theorem packet_shift_int (f : Total) (x : Space) :
    Integrable (fun z : Phase => k.f (x-z.1) • packet m q f z) ν := by
  obtain ⟨M,_,a⟩ := boundK k
  exact (packet_int m q pm f).bdd_smul M
    (k.smooth.continuous.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable
    (ae_of_all _ fun _ => a _)

theorem packet_shift (f : Total) (x : Space) :
    (∫ z : Phase, k.f (x-z.1) • packet m q f z ∂ν) =
      (localQ q k f x,localJ m q pm k f x) := by
  rw [integral_prod _ (packet_shift_int m q pm k f x)]
  have d (y : Space) : (∫ z : Species.Momentum, k.f (x-y) • packet m q f (y,z) ∂μ) =
      k.f (x-y) • (∫ z : Species.Momentum, packet m q f (y,z) ∂μ) := integral_smul _ _
  simp_rw [d]
  apply Prod.ext
  · change ContinuousLinearMap.fst ℝ ℝ Space _ = _
    rw [← (ContinuousLinearMap.fst ℝ ℝ Space).integral_comp_comm
      ((packet_shift_int m q pm k f x).integral_prod_left.congr (ae_of_all _ fun y => d y))]
    apply integral_congr_ae
    filter_upwards [(packet_int m q pm f).prod_right_ae] with y i
    rw [map_smul,← (ContinuousLinearMap.fst ℝ ℝ Space).integral_comp_comm i]
    exact mul_comm _ _
  change ContinuousLinearMap.snd ℝ ℝ Space _ = _
  rw [← (ContinuousLinearMap.snd ℝ ℝ Space).integral_comp_comm
    ((packet_shift_int m q pm k f x).integral_prod_left.congr
      (ae_of_all _ fun y => d y))]
  apply integral_congr_ae
  filter_upwards [(packet_int m q pm f).prod_right_ae,current_eq m q pm f,
    (weighted_int m q pm f).prod_right_ae] with y i a b
  rw [map_smul,← (ContinuousLinearMap.snd ℝ ℝ Space).integral_comp_comm i,a]
  congr 1
  exact readE.integral_comp_comm b

end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
