/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedNormal

/-! # The full averaged cone bound for the kinetic pulse -/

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

open Real

variable {m : Fin 6 → ℝ} {b : Symbol} {c : Profile} {rate : Fin 6 → ℝ → ℝ} {L : ℝ}

theorem size_integral {T : ℝ} (k : MaxwellGroup.Kernel) (p : 0 ≤ T) (u : History T) (H : ℝ)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ∫ s in (0:ℝ)..t, size k p u H s :=
  intervalIntegral.integral_nonneg ht (fun _ _ => zero_le_one.trans (size_one _ _ _ _ _))

/-- Both time and angle have been integrated. No kernel derivative, device
radius or inverse rotation step enters the constant. -/
theorem cone_uniform (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (e : Smooth b)
    (cc : ∀ i, Continuous (c i)) (h : ∀ i, Measurable (rate i))
    (sg : Sample.Singular L rate) (C H S ρ : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {T M N P R δ : ℝ} {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
        {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field} {x₀ : Total}
        {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
        {r : Pulse a h m pm k p D δ R x₀ u₀ u f}, Caps r C H L S →
        ∀ {K : Space → ℝ}, ContDiff ℝ 1 K → HasCompactSupport K →
        (∫ x, |K x|) ≤ 1 → ∀ t ∈ Icc 0 T,
        |1/(4*π) * ∫ s in (0:ℝ)..t, ∫ w : Ray, moment (light K t w c b) s (f s) ∂sphereLaw| ≤
        A + A * ∫ s in (0:ℝ)..t, size k p u H s := by
  obtain ⟨X,px,x⟩ := normal_uniform pm q e cc h sg C H S ρ
  obtain ⟨Y,py,y⟩ := tangent_uniform pm e C L
  let B := |S| * Y + sphereLaw.real univ * X
  have pb : 0 ≤ B := by unfold B; positivity
  refine ⟨|1/(4*π)| * B,by positivity,?_⟩
  intro T M N P R δ G a k p D x₀ u₀ u f r cap K ck hk nk t ht
  let F (w : Ray) (s : ℝ) := moment (light K t w c b) s (f s)
  let G' (w : Ray) (s : ℝ) := moment (light K t w 0 (tangential m b)) s (f s)
  let J := ∫ s in (0:ℝ)..t, size k p u H s
  have jp : 0 ≤ J := size_integral k p u H ht.1
  have i := interchange (F := F) (stopped_moments r (light_family e cc ck t)) ht
  have j := interchange (F := G') (stopped_moments r (light_family (c := 0)
    (tangential_smooth pm e) (fun _ => continuous_const) ck t)) ht
  have d : |(∫ s in (0:ℝ)..t, ∫ w, F w s ∂sphereLaw) -
      (∫ s in (0:ℝ)..t, ∫ w, G' w s ∂sphereLaw)| ≤ sphereLaw.real univ * (X + X * J) := by
    rw [i.2,j.2,← integral_sub i.1 j.1,← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const (X + X * J)) ?_).trans ?_
    · filter_upwards with w
      rw [Real.norm_eq_abs]
      exact x cap ck hk nk t ht w
    rw [integral_const,smul_eq_mul]
  have a₁ : |∫ s in (0:ℝ)..t, ∫ w, G' w s ∂sphereLaw| ≤ |S| * Y := by
    refine (from_zero ht.1 (continuous_const (y := Y)) ?_).trans ?_
    · intro s hs
      have h₀ : s ∈ Icc 0 T := Icc_subset_Icc_right ht.2 hs
      have l := y ck hk nk ((r.evolution.box s h₀).mono (cap.phase s h₀))
        (cap.support s h₀) (t-s)
      simpa only [G',moment,eval,light,Pi.zero_apply,mul_zero,zero_add,tangential] using l
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
    exact mul_le_mul_of_nonneg_right ((ht.2.trans cap.time).trans (le_abs_self S)) py
  have c₀ := (abs_sub_abs_le_abs_sub _ _).trans d
  change |1/(4*π) * (∫ s in (0:ℝ)..t, ∫ w, F w s ∂sphereLaw)| ≤
    |1/(4*π)| * B + |1/(4*π)| * B * J
  rw [abs_mul,mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold B
  linarith [mul_nonneg (mul_nonneg (abs_nonneg S) py) jp]

end Retarded

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
