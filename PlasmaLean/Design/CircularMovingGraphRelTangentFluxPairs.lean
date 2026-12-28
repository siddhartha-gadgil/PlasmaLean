/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentFluxRead

/-! # Carrier and current readings of a supported stopped-run slice -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval ContDiff
namespace Conduction.Transit.Flux
open Rel.Average Rel.Kernel.Local.Reaction Pulse RelJump

variable {h b R z t T L e a : ℝ} {p x u : Space}


open PlanarResponse.Opening

def carriersTest (y : Species.Momentum) := carrierWeight y.1

def signedTest (e : ℝ) (y : Species.Momentum) := charges e y.1 * normal y.1 y.2

theorem carriers_bounded : Bounded carriersTest ‖carrierWeight‖ :=
  ⟨(measurable_of_finite carrierWeight).comp measurable_fst,fun y => norm_le_pi_norm carrierWeight y.1⟩

theorem signed_bounded (e : ℝ) : Bounded (signedTest e) ‖charges e‖ := by
  constructor
  · exact measurable_from_prod_countable_right fun i =>
      (continuous_const.mul (normal_smooth i).continuous).measurable
  intro y
  rw [signedTest,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (show ‖normal _ _‖ ≤ 1 by
    rw [Real.norm_eq_abs]; exact normal_bound _ _)).trans (norm_le_pi_norm _ _)

theorem velocity_bounded (e a : ℝ) : Bounded (velocityWeight e a) ‖charges e‖ := by
  constructor
  · exact measurable_from_prod_countable_right fun i =>
      ((gate_smooth e a i).continuous.mul (normal_smooth i).continuous).measurable
  intro y
  rw [velocityWeight,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (show ‖normal _ _‖ ≤ 1 by
    rw [Real.norm_eq_abs]; exact normal_bound _ _)).trans (gate_norm _ _ _ _)

def Supported (L : ℝ) (f : Total) : Prop :=
  ∀ᵐ z ∂Species.ν, z.2.2 ∉ closedBall 0 L → f z = 0

variable {f : Total}

theorem carriers_ae (off : Supported L f) :
    kineticCarriers L f =ᵐ[volume] reading carriersTest f := by
  filter_upwards [(carriers_bounded.phase_int f).prod_right_ae, Measure.ae_ae_of_ae_prod off]
    with x i a
  rw [reading,integral_prod _ i,integral_count,kineticCarriers]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [←integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  filter_upwards [species_ae a j] with p hp
  by_cases k : p ∈ closedBall 0 L
  · rw [indicator_of_mem k]
    rfl
  rw [indicator_of_notMem k,hp k,zero_mul]

theorem signed_ae (off : Supported L f) (e : ℝ) :
    (fun x => kineticCurrent e L f x 1) =ᵐ[volume] reading (signedTest e) f := by
  filter_upwards [kinetic_eq off e,Species.current_eq masses (charges e) masses_pos f,
    (Species.weighted_int masses (charges e) masses_pos f).prod_right_ae] with x h eq i
  change Integrable (fun y => f (x,y) • Species.weight masses (charges e) y) Species.μ at i
  rw [h,eq]
  change (coord.comp readE) (∫ y, f (x,y) • Species.weight masses (charges e) y ∂Species.μ) = _
  rw [← (coord.comp readE).integral_comp_comm i,reading]
  refine integral_congr_ae (ae_of_all _ ?_)
  intro y
  dsimp only
  rw [map_smul,Species.weight,map_smul]
  rfl

theorem kinetic_int (off : Supported L f) (e : ℝ) (c : Space) :
    Integrable (fun x => |kineticCurrent e L f (x+c) 1|) ∧
    Integrable (fun x => kineticCarriers L f (x+c)) :=
  ⟨(((signed_bounded e).reading_int f).congr (signed_ae off e).symm).abs.comp_add_right c,
    ((carriers_bounded.reading_int f).congr (carriers_ae off).symm).comp_add_right c⟩

theorem temporal_int {f : ℝ → Total} (flow : Continuous f)
    (off : ∀ t ∈ Ioc 0 T, Supported L (f t)) (e : ℝ) (c : Space) (K : Set Space) :
    IntegrableOn (fun t => ∫ x in K, |kineticCurrent e L (f t) (x+c) 1|) (Ioc 0 T) ∧
    IntegrableOn (fun t => ∫ x in K, kineticCarriers L (f t) (x+c)) (Ioc 0 T) := by
  have a := (signed_bounded e).patch_cont c K (fun x => |x|) abs_zero abs_abs_sub_abs_le_abs_sub
  have b := carriers_bounded.patch_cont c K id rfl (fun _ _ => le_rfl)
  have q := (measurePreserving_add_right volume c).quasiMeasurePreserving
  constructor
  · refine (a.comp flow).integrableOn_Ioc.congr_fun ?_ measurableSet_Ioc
    intro t ht
    exact integral_congr_ae (ae_restrict_of_ae ((q.ae (signed_ae (off t ht) e)).mono
      (fun _ l => congrArg abs l.symm)))
  refine (b.comp flow).integrableOn_Ioc.congr_fun ?_ measurableSet_Ioc
  intro t ht
  exact integral_congr_ae (ae_restrict_of_ae (q.ae (carriers_ae (off t ht)).symm))

end Conduction.Transit.Flux
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
