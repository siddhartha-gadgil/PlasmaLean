/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelCapTransportProduct

/-! # Local spacetime bounds for the pair of force fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Transport

open scoped RealInnerProductSpace




variable {b : Space} {r T : ℝ}

theorem field_int (W : MaxwellGroup.State) (b : Space) (r : ℝ) :
    IntegrableOn (⇑W) (ball b r) := by
  have : IsFiniteMeasure (volume.restrict (ball b r)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  exact ((Lp.memLp W).restrict _).integrable (by norm_num)

theorem field_bound (W : MaxwellGroup.State) (b : Space) (r : ℝ) :
    ∫ x in ball b r, ‖W x‖ ≤ Real.sqrt (volume.real (ball b r))*‖localization b r W‖ := by
  have : IsFiniteMeasure (volume.restrict (ball b r)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (ball b r))
    Real.HolderConjugate.two_two (f:=fun _ => (1:ℝ)) (g:=fun y => ‖W y‖)
    (ae_of_all _ fun _ => zero_le_one) (ae_of_all _ fun _ => norm_nonneg _)
    (memLp_const _) (by simpa using ((Lp.memLp W).norm.restrict (ball b r)))
  have l := local_norm b r W
  rw [ballEnergy] at l
  simpa only [one_mul,Real.rpow_two,← Real.sqrt_eq_rpow,one_pow,setIntegral_const,
    smul_eq_mul,mul_one,← l,Real.sqrt_sq (norm_nonneg _)] using h

def pair (W : MaxwellGroup.State) (D : Space → Space) (x : Space) : Values := (W x,D x)

theorem pair_meas (W : MaxwellGroup.State) {D : Space → Space} (m : Measurable D) :
    Measurable (pair W D) := (Lp.stronglyMeasurable W).measurable.prodMk m

theorem pair_int (W : MaxwellGroup.State) {D : Space → Space} (i : IntegrableOn D (ball b r)) :
    IntegrableOn (pair W D) (ball b r) :=
  (field_int W b r).prodMk i

theorem pair_bound (W : MaxwellGroup.State) {D : Space → Space} (i : IntegrableOn D (ball b r)) :
    ∫ x in ball b r, ‖pair W D x‖ ≤ Real.sqrt (volume.real (ball b r))*‖localization b r W‖ +
      ∫ x in ball b r, ‖D x‖ := by
  have f := field_int W b r
  calc
    _ ≤ ∫ x in ball b r, ‖W x‖ + ‖D x‖ := by
      apply integral_mono (pair_int W i).norm (f.norm.add i.norm)
      intro x
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    _ ≤ _ := by
      rw [integral_add f.norm i.norm]
      gcongr
      exact field_bound W b r

theorem pair_dist (U W : MaxwellGroup.State) {D H : Space → Space}
    (i : IntegrableOn H (ball b r)) (j : IntegrableOn D (ball b r)) :
    ∫ x in ball b r, ‖pair U H x - pair W D x‖ ≤
      Real.sqrt (volume.real (ball b r))*dist (localization b r U) (localization b r W) +
        ∫ x in ball b r, ‖H x - D x‖ := by
  rw [dist_eq_norm,← map_sub]
  apply le_trans _ (pair_bound (U-W) (i.sub j))
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub U W)] with x e
  simp only [pair,e,Pi.sub_apply]
  rfl

theorem response_bound (V : MaxwellGroup.State) {J : ℝ → MaxwellGroup.State}
    (i : IntegrableOn J (Ioc 0 T)) {t : ℝ} (p : t ∈ Icc 0 T) :
    ‖forced V (fun s => -J s) t‖ ≤ ‖V‖ + ∫ s in Ioc 0 T, ‖J s‖ := by
  rw [forced,LinearIsometry.norm_map,interaction]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [intervalIntegral.integral_of_le p.1]
  apply (norm_integral_le_integral_norm _).trans
  simp only [LinearIsometry.norm_map,norm_neg]
  exact setIntegral_mono_set i.norm (ae_of_all _ fun _ => norm_nonneg _)
    (ae_of_all _ (fun _ h => Ioc_subset_Ioc_right p.2 h))

end Transport

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
