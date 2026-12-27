/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelExteriorWindow

/-! # Local Kato inequality on arbitrary prefixes with prescribed forces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Exterior
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field}
    {x₀ : Total} {f : ℝ → Total}
    {φ χ : Weight}

variable {ψ : ℝ × Space → ℝ} {Y : Profile} {t α : ℝ}

theorem electric_integrals (D : Flight.Field) (c : Continuous ψ) (s : HasCompactSupport ψ) :
    (∀ t, Integrable (fun x => ‖D.val t x‖ * ψ (t,x))) ∧
    Continuous (fun t => ∫ x, ‖D.val t x‖ * ψ (t,x)) := by
  let K := Prod.snd '' tsupport ψ
  have k : IsCompact K := s.isCompact.image continuous_snd
  have a : Continuous (Function.uncurry (fun t x => ‖D.val t x‖ * ψ (t,x))) := D.cont.norm.mul c
  constructor
  · intro t
    exact (a.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact k fun x hx =>
        ⟨(t,x),subset_tsupport _ (right_ne_zero_of_mul hx),rfl⟩)
  · have e (t) : (∫ x in K, ‖D.val t x‖ * ψ (t,x)) = ∫ x, ‖D.val t x‖ * ψ (t,x) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      by_contra h
      exact hx ⟨(t,x),subset_tsupport _ (right_ne_zero_of_mul h),rfl⟩
    simp_rw [← e]
    exact continuous_parametric_integral_of_continuous a k

theorem stream_cancel (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (D H : Flight.Field)
    (c : ContDiff ℝ 1 ψ)
    (e : ∀ i x p, ‖p‖ ≤ R → φ i =ᶠ[𝓝 (t,x,p)] fun z => ψ (z.1,z.2.1))
    (bound : ∀ x v, ‖v‖ ≤ 1 → fderiv ℝ ψ (t,x) (1,v) ≤ -α * ψ (t,x))
    (z : Phase) (hz : ‖z.2.2‖ ≤ R) :
    eval (stream m q D H φ) t z ≤ -α * eval φ t z := by
  let X := (t,z.1,z.2.2)
  have u := (c.differentiable one_ne_zero (t,z.1)).hasFDerivAt.comp X
    ((ContinuousLinearMap.fst ℝ ℝ Point).hasFDerivAt.prodMk
      ((ContinuousLinearMap.fst ℝ Space Space).hasFDerivAt.comp X
        (ContinuousLinearMap.snd ℝ ℝ Point).hasFDerivAt))
  unfold eval stream
  rw [(e _ _ _ hz).fderiv_eq,(e _ _ _ hz).eq_of_nhds]
  erw [u.fderiv]
  exact bound _ _ (Average.V_bound (pm _) _)

theorem stream_moment (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (D H : Flight.Field)
    (c : ContDiff ℝ 1 ψ) (w : ∀ i, ContDiff ℝ 1 (φ i)) (j : ∀ i, HasCompactSupport (φ i))
    (e : ∀ i x p, ‖p‖ ≤ R → φ i =ᶠ[𝓝 (t,x,p)] fun z => ψ (z.1,z.2.1))
    (bound : ∀ x v, ‖v‖ ≤ 1 → fderiv ℝ ψ (t,x) (1,v) ≤ -α * ψ (t,x))
    {u : Total} (off : ∀ᵐ z ∂ν, R < ‖z.2.2‖ → u z = 0) :
    moment (stream m q D H φ) t (absolute u) ≤ -α * moment φ t (absolute u) := by
  have y : Test φ := ⟨fun i => (w i).continuous,j⟩
  unfold moment
  rw [← integral_const_mul]
  apply integral_mono_ae ((stream_test m q D H w j pm).weighted _ _)
    ((y.weighted _ _).const_mul _)
  filter_upwards [off,absolute_ae u] with z o a
  simp only [a]
  rcases le_or_gt ‖z.2.2‖ R with h|h
  · rw [mul_left_comm (-α)]
    exact mul_le_mul_of_nonneg_left (stream_cancel m q pm D H c e bound z h) (abs_nonneg _)
  simp [o h]

def wdist (ψ : ℝ × Space → ℝ) (f : ℝ → Total) (V : ℝ → Cell) (t : ℝ) :=
  ∫ x, ‖atPoint (f t) x - V t‖ * ψ (t,x)

theorem distance_moment (cut : Cut φ (fun x => ψ (t,x)) t R) (w : Test φ) (d : Test χ)
    (e : ∀ x, ψ (t,x) ≠ 0 → Matches χ Y t x)
    {V : ℝ → Cell} (v : ⇑(V t) =ᵐ[Species.μ] value Y t)
    (out : ∀ᵐ y ∂Species.μ, R < ‖y.2‖ → V t y = 0)
    (off : ∀ᵐ z ∂ν, R < ‖z.2.2‖ → f t z = 0) :
    moment φ t (absolute (f t - d.density t)) = wdist ψ f V t := by
  rw [moment_to_fiber w]
  exact integral_congr_ae (distance_fiber cut d e v out off)


end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Exterior
