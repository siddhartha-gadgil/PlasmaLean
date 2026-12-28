/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEveryDensity

/-! # Gauss measurements for the SI thermal system -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open GraphMetric.Cuts Sample
namespace Every

variable {b : Calibrated} {P : Parameters} {rate : Fin 6 → ℝ → ℝ}
    {L R M e t D : ℝ} {g : Fin 6 → Spacetime → Space → ℝ} {x₀ : Total}
    {U : MaxwellGroup.State} {H : Space → Space} {J : ℝ → MaxwellGroup.State}
    {u : ℝ → Space → Cell} {a : Space → ℝ}
open Spatial
variable {W : Set Space} {s : SI.System W} {ε K : ℝ}


theorem dilation (f : Space → ℝ) :
    (∫ x, f x) = SI.light ^ 3 * ∫ x, f (SI.light • x) := by
  let G := fun x : Space => f (SI.light • x)
  have q : (∫ x, G (Spatial.back x)) = SI.light ^ 3 * ∫ x, G x := by
    unfold Spatial.back
    rw [Measure.integral_comp_inv_smul_of_nonneg volume G light_pos.le,smul_eq_mul]
    simp [Space]
  simpa only [G,Spatial.back,smul_inv_smul₀ light_pos.ne'] using q

theorem si_law (he : 0 < ε) (d : Spatial.Thermal s b P u)
    (o : Observed W U H J K) (ho : o.Every)
    (eq : ∀ t x, s.E t x = electricUnit ε • o.E t (Spatial.back x))
    (ht : t ∈ Icc (0:ℝ) 10) (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (wa : tsupport a ⊆ W)
    (law : -(∫ x, fderiv ℝ (spatialTest a) x (readE (forced U (fun s => -J s) t x))) =
      ∫ x, spatialTest a x * net (chargeUnit ε) (u t x)) :
    -testFlux a s.E t = testMass a (Operation.input s b P u).state.charge t / ε := by
  obtain ⟨_,_,sub,ds⟩ := test_scale ca ka wa
  let F := fun x => readE (forced U (fun s => -J s) t x)
  have f : testFlux a s.E t =
      SI.light ^ 3 * ((electricUnit ε / SI.light) * ∫ x, fderiv ℝ (spatialTest a) x (F x)) := by
    rw [testFlux,dilation]
    congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ho t ht] with x h
    rw [eq,Spatial.back,inv_smul_smul₀ light_pos.ne',map_smul,smul_eq_mul]
    by_cases hx : x ∈ meterSet W
    · rw [(h hx).1,ds,smul_apply,smul_eq_mul,div_mul_eq_mul_div]
      unfold F
      have := light_pos
      field_simp
    have z := fderiv_of_notMem_tsupport ℝ (mt (@sub x) hx)
    rw [z,zero_apply,mul_zero]
    rw [ds] at z
    rw [(smul_eq_zero.mp z).resolve_left light_pos.ne',zero_apply,mul_zero]
  rw [f,← mul_neg,← mul_neg,show -(∫ x, fderiv ℝ (spatialTest a) x (F x)) = _ from law,
    testMass,si_charge d,dilation (fun x => a x * _),mul_div_assoc]
  congr 1
  rw [← integral_const_mul,← integral_div]
  apply integral_congr_ae
  dsimp only
  filter_upwards with x
  rw [Spatial.back,inv_smul_smul₀ light_pos.ne',spatialTest,net_eq,net_eq]
  have h := (units he).2.2
  linear_combination (a (SI.light • x) * (rawCount (u t x) 0 + rawCount (u t x) 1 -
    rawCount (u t x) 2 + 2 * (rawCount (u t x) 3 + rawCount (u t x) 4))) * h

theorem si_gauss (w : WholePulse b P masses (charges (chargeUnit ε)) rate 10 L R M g x₀ U H J)
    (p : Traces b P masses (charges (chargeUnit ε)) rate 10 L R M g x₀ U H J u)
    {M₀ P₀ R₀ : ℝ} (j : Prepared (chargeUnit ε) M₀ P₀ R₀ x₀ U) (pm : 0 ≤ M)
    (hr : ∀ i, Measurable (rate i)) (sg : Singular L rate)
    (he : 0 < ε) (d : Spatial.Thermal s b P u)
    (o : Observed W U H J K) (ho : o.Every)
    (eq : ∀ t x, s.E t x = electricUnit ε • o.E t (Spatial.back x)) :
    Gauss W 10 ε (Operation.input s b P u).state.charge s.E := by
  refine ⟨he,fun t _ => si_density d p t,?_,fun t ht a ca ka wa =>
    si_law he d o ho eq ht ca ka wa (test_gauss w p j pm hr sg ht
      (test_scale ca ka wa).1 (test_scale ca ka wa).2.1)⟩
  intro t _
  have a : Measurable (s.E t) := by
    rw [show s.E t = _ from funext (eq t)]
    exact (o.measE.of_uncurry_left.comp back_meas).const_smul (electricUnit ε)
  intro x _
  refine ⟨ball x 1,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x one_pos),?_⟩
  refine (integrableOn_const (C:=‖electricUnit ε‖ * K) measure_ball_lt_top.ne).mono'
    a.aestronglyMeasurable.restrict ?_
  filter_upwards with y
  rw [eq,norm_smul]
  exact mul_le_mul_of_nonneg_left (o.bound t _).1 (norm_nonneg _)

end Every
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
