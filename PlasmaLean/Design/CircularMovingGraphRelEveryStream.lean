/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelEverySource

import TauCeti.MeasureTheory.Integral.Bochner.Lp

/-! # Absolute time integrability of the force in the kinetic pairing -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

namespace Every

variable {b : Calibrated} {P : Parameters} {m q : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S L R M : ℝ} {g : Fin 6 → Spacetime → Space → ℝ} {x₀ : Total}
    {U : MaxwellGroup.State} {H : Space → Space} {J : ℝ → MaxwellGroup.State}
open Sample Transport
variable {φ : Weight} (w : WholePulse b P m q rate S L R M g x₀ U H J)


def flux (m q : Fin 6 → ℝ) (L : ℝ) (g : Fin 6 → Spacetime → Space → ℝ)
    (U : MaxwellGroup.State) (H : Space → Space) (J : ℝ → MaxwellGroup.State)
    (φ : Weight) (t : ℝ) :=
  ∫ x, integralTest (streaming m q φ t x (pair (forced U (fun s => -J s) t) H x))
    (stateAt L g t x)

include w in
theorem flux_meas (mh : Measurable H) (mp : ∀ i, 0 < m i)
    (d : ∀ i, ContDiff ℝ 1 (φ i)) :
    AEStronglyMeasurable (flux m q L g U H J φ) (volume.restrict (Ioc 0 S)) := by
  let F := forced U (fun s => -J s)
  have j : Integrable F (volume.restrict (Ioc 0 S)) :=
    w.continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  obtain ⟨Y,my,ey,_⟩ := j.exists_integral_Lp_representative (Or.inr inferInstance)
  obtain ⟨v,mv,ev⟩ := Discrepancy.joint_3d w.density
  let W := fun (z : ℝ × Space) y => v (WithLp.toLp 2 z) y *
    streaming m q φ z.1 z.2 (Y z.1 z.2,H z.2) y
  have l : Measurable (Function.uncurry W) := by
    have c : Continuous (fun y : Species.Momentum => Average.V (m y.1) y.2) :=
      continuous_prod_of_discrete_left.mpr fun i => (Average.V_smooth (mp i)).continuous
    have k : Continuous (fun y : Species.Momentum => Transport.kick (m y.1) (q y.1) y.2) :=
      continuous_prod_of_discrete_left.mpr fun i => kick_cont (mp i) (q i)
    have e : Continuous (fun y : Fin 6 × ℝ × Point => fderiv ℝ (φ y.1) y.2) :=
      continuous_prod_of_discrete_left.mpr fun i => (d i).continuous_fderiv one_ne_zero
    have a := e.comp (show Continuous (fun z : (ℝ × Space) × Species.Momentum =>
      (z.2.1,z.1.1,z.1.2,z.2.2)) by fun_prop)
    have r : Measurable (fun z : (ℝ × Space) × Species.Momentum => (Y z.1.1 z.1.2,H z.1.2)) :=
      (my.measurable.comp measurable_fst).prodMk (mh.comp measurable_fst.snd)
    have e : Continuous (fun y : ((ℝ × Space) × Species.Momentum) × Values =>
        streaming m q φ y.1.1.1 y.1.1.2 y.2 y.1.2) :=
      (a.comp continuous_fst).clm_apply ((continuous_const.prodMk
      ((c.comp continuous_fst.snd).prodMk continuous_const)).add
       ((k.comp continuous_fst.snd).clm_apply continuous_snd))
    exact (mv.comp (((WithLp.measurable_toLp 2 _).comp measurable_fst).prodMk
      measurable_snd)).mul (e.measurable.comp (measurable_id.prodMk r))
  have u : StronglyMeasurable (Function.uncurry (fun (t : ℝ) x => ∫ y, W (t,x) y ∂Species.μ)) :=
    l.stronglyMeasurable.integral_prod_right
  refine (u.integral_prod_right (ν:=volume)).aestronglyMeasurable.congr ?_
  filter_upwards [ey,Measure.ae_ae_of_ae_prod (in_width ev)] with t e r
  apply integral_congr_ae
  filter_upwards [e,r] with x j k
  apply integral_congr_ae
  filter_upwards [k] with y h
  change v (WithLp.toLp 2 (t,x)) y * streaming m q φ t x (Y t x,H x) y =
    cellsOf L g (WithLp.toLp 2 (t,x)) y * streaming m q φ t x (F t x,H x) y
  rw [j,h]

include w in
theorem stream (pm : 0 ≤ M) (mh : Measurable H)
    (ih : IntegrableOn H (ball 0 (R+1))) (mp : ∀ i, 0 < m i)
    (a : Test φ) (d : ∀ i, ContDiff ℝ 1 (φ i)) :
    IntegrableOn (flux m q L g U H J φ) (Ioc 0 S) := by
  let F := forced U (fun s => -J s)
  obtain ⟨C,k⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (w.continuous.continuousOn (s:=Icc 0 S))
  obtain ⟨B,h⟩ := streaming_growth mp q d a.supp
  let D := ball (0:Space) (R+1)
  let Y := capacity (sensors pm L) L B
  let Z := Real.sqrt (volume.real D)*C + ∫ x in D, ‖H x‖
  refine Integrable.of_bound (flux_meas w mh mp d) (Y*(volume.real D + Z)) ?_
  filter_upwards [w.support,ae_restrict_mem measurableSet_Ioc,
    Measure.ae_ae_of_ae_prod (in_width (stationary w pm).cells)] with t off ht j
  have p : IntegrableOn (fun _ : Space => (1:ℝ)) D := integrableOn_const measure_ball_lt_top.ne
  have q' := pair_int (F t) ih
  have o := (integrable_indicator_iff (show MeasurableSet D from measurableSet_ball)).mpr
    ((p.add q'.norm).const_mul Y)
  refine (norm_integral_le_of_norm_le o ?_).trans ?_
  · filter_upwards [j,off] with x h₁ h₂
    by_cases m₀ : x ∈ D
    · rw [indicator_of_mem m₀]
      exact (h t).bound h₁.limit x _
    rw [indicator_of_notMem m₀,stateAt,h₂ (fun r => m₀ (closedBall_subset_ball (by linarith) r))]
    suffices e : integralTest (streaming m q φ t x (pair (F t) H x)) 0 = 0 by
      change ‖integralTest (streaming m q φ t x (pair (F t) H x)) 0‖ ≤ 0
      rw [e,norm_zero]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with y hy
    rw [hy,Pi.zero_apply,zero_mul]
  simp only [Pi.add_apply]
  rw [integral_indicator (show MeasurableSet D from measurableSet_ball),integral_const_mul,integral_add p q'.norm,
    setIntegral_const,smul_eq_mul,mul_one]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (capacity_nonneg _ _ (h t).nonneg)
  exact (pair_bound (F t) ih).trans (add_le_add (mul_le_mul_of_nonneg_left
    ((localization_bound ..).trans (k t (Ioc_subset_Icc_self ht))) (Real.sqrt_nonneg _)) le_rfl)

end Every

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
