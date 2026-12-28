/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEveryConservation

/-! # All-time charge measurements from Maxwell propagation -/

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

open MaxwellGroup.Kirchhoff

theorem electric_gradient (c : ContDiff ℝ ∞ a)
    (ψ : ScalarTest) (e : ∀ x, ψ x = (a x:ℂ)) (x : Space) :
    gradients ψ 0 x = injection (gradient a x) := by
  have h (i) : lineDeriv ℝ ψ x (coord i) = (gradient a x i : ℂ) := by
    have g := Complex.ofRealCLM.hasFDerivAt.comp x
      ((c.differentiable (by simp) x).hasFDerivAt)
    rw [show Complex.ofRealCLM ∘ a = ⇑ψ from (funext e).symm] at g
    rw [g.differentiableAt.lineDeriv_eq_fderiv,g.fderiv,ContinuousLinearMap.comp_apply,
      ← inner_gradient_left,coord,EuclideanSpace.inner_single_right]
    simp
  ext i
  fin_cases i <;> simp [gradients,part_apply,h,injection] <;> simp [lineDeriv]

theorem field_gradient (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) :
    ∃ ψ : ScalarTest, ∀ V : MaxwellGroup.State,
      (∫ x, fderiv ℝ a x (readE (V x))) =
        (inner ℂ ((gradients ψ 0).toLp 2 volume) V).re := by
  let ψ := (ka.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ca)
  refine ⟨ψ,fun V => ?_⟩
  rw [L2.inner_def,← Complex.reCLM_apply,← Complex.reCLM.integral_comp_comm
    (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [(gradients ψ 0).coeFn_toLp (p:=2) (by norm_num)] with x l
  rw [l,electric_gradient ca ψ (fun _ => rfl),Complex.reCLM_apply,
    ← inner_gradient_left,real_inner_comm,← pair_inj,← inner_conj_symm]
  exact Complex.conj_re _

theorem test_gauss (w : WholePulse b P masses (charges e) rate 10 L R M g x₀ U H J)
    (p : Traces b P masses (charges e) rate 10 L R M g x₀ U H J u)
    {M₀ P₀ R₀ : ℝ} (j : Prepared e M₀ P₀ R₀ x₀ U) (pm : 0 ≤ M)
    (hr : ∀ i, Measurable (rate i)) (sg : Singular L rate)
    (ht : t ∈ Icc (0:ℝ) 10) (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) :
    -(∫ x, fderiv ℝ a x (readE (forced U (fun s => -J s) t x))) =
      ∫ x, a x * net e (u t x) := by
  obtain ⟨ψ,l⟩ := field_gradient ca ka
  have h := j.2.2 ψ 0 (by apply HasCompactSupport.intro isCompact_empty; intros; rfl)
  rw [MaxwellGroup.divergence,neg_eq_zero] at h
  let Y := (gradients ψ 0).toLp 2 volume
  have k : IntervalIntegrable (fun s => inner ℂ Y (J s)) volume 0 t :=
    ((innerSL ℂ Y).integrable_comp w.timeInt).intervalIntegrable
  rw [continuity_charge w p j.1 pm hr sg ht ca ka,l,
    MaxwellGroup.gauss (g:=fun s => -J s) U (w.timeInt.neg.intervalIntegrable) (gradient_graph ψ 0),h,zero_add]
  simp_rw [inner_neg_right,l]
  rw [intervalIntegral.integral_neg,Complex.neg_re,neg_neg]
  exact (Complex.reCLM.intervalIntegral_comp_comm k).symm

end Every
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
