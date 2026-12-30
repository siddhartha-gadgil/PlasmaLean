/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailCone
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularBoxTailNormal

/-! # Averaged tail criterion for bounded angular strengths -/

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

namespace Tail


open Real



variable {m : Fin 6 → ℝ} {b : Symbol} {c : Profile} {rate : Fin 6 → ℝ → ℝ} {A : ℝ}

theorem cone_box (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (e : Smooth b)
    (cc : ∀ i, Continuous (c i)) (U : ℝ) (pa : 1 ≤ A) (C H S ρ : ℝ) :
    ∃ X ≥ 0, ∀ L ≥ A, ∀ (G : ℝ → Cell → Cell) (J : ℝ),
      ∃ η > 0, ∀ {α : Fin 6 → ℝ} (_ha : ∀ i, α i ∈ Icc (0:ℝ) U)
      {rate : Fin 6 → ℝ → ℝ} (_law : rate = fun i t => α i / t^3)
      (h : ∀ i, Measurable (rate i)), ∀ {T M N P R δ : ℝ} {a : Source q T ρ M N P G}
        {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field} {x₀ : Total}
        {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
        {r : Pulse a h m pm k p D δ R x₀ u₀ u f}, Budget r C H A L S J →
        ∀ {K : Space → ℝ}, ContDiff ℝ 1 K → HasCompactSupport K →
        (∫ x, |K x|) ≤ 1 → ∀ t ∈ Icc 0 T, scan A f K t ≤ η →
        |1/(4*π) * ∫ s in (0:ℝ)..t, ∫ w : Ray, moment (light K t w c b) s (f s) ∂sphereLaw| ≤
        X + X * ∫ s in (0:ℝ)..t, size k p u H s := by
  obtain ⟨X,px,x⟩ := normal_box pm q e cc U pa C H S ρ
  obtain ⟨Y,py,y⟩ := tangent_uniform pm e C A
  let B := |S| * Y + sphereLaw.real univ * X + 1
  have pb : 0 ≤ B := by unfold B; positivity
  refine ⟨|1/(4*π)| * B,by positivity,?_⟩
  intro L la G J
  obtain ⟨X₁,p₁,x₁⟩ := x L la G J
  obtain ⟨Y₁,p₂,y₁⟩ := y L
  refine ⟨1/(X₁+Y₁+1),by positivity,?_⟩
  intro α ha rate law h T M N P R δ a k p D x₀ u₀ u f r cap K ck hk nk t ht sm
  let F (w : Ray) (s : ℝ) := moment (light K t w c b) s (f s)
  let G' (w : Ray) (s : ℝ) := moment (light K t w 0 (tangential m b)) s (f s)
  let O := ∫ s in (0:ℝ)..t, size k p u H s
  have jp : 0 ≤ O := size_integral k p u H ht.1
  have i := interchange (F := F) (stopped_moments r (light_family e cc ck t)) ht
  have j := interchange (F := G') (stopped_moments r (light_family (c := 0)
    (tangential_smooth pm e) (fun _ => continuous_const) ck t)) ht
  have ct := pass_cont r ck.continuous hk A t
  have l := interchange ct ht
  have d : |(∫ s in (0:ℝ)..t, ∫ w, F w s ∂sphereLaw) -
      (∫ s in (0:ℝ)..t, ∫ w, G' w s ∂sphereLaw)| ≤
        sphereLaw.real univ * (X + X * O) + X₁ * scan A f K t := by
    rw [i.2,j.2,← integral_sub i.1 j.1,← Real.norm_eq_abs]
    have u : Integrable (fun _ => X + X * O) sphereLaw := integrable_const _
    have v := l.1.const_mul X₁
    refine (norm_integral_le_of_norm_le (u.add v) ?_).trans ?_
    · filter_upwards with w
      rw [Real.norm_eq_abs]
      exact x₁ ha law h cap ck hk nk t ht w
    rw [integral_add' u v,integral_const,smul_eq_mul,integral_const_mul]
    exact le_rfl
  have a₁ : |∫ s in (0:ℝ)..t, ∫ w, G' w s ∂sphereLaw| ≤
      |S| * Y + Y₁ * scan A f K t := by
    refine (split_time (H:=fun _ => Y) (N:=Y₁) ht.1 intervalIntegrable_const
      (radial_int ct ht) ?_).trans ?_
    · intro s hs
      have h₀ : s ∈ Icc 0 T := Icc_subset_Icc_right ht.2 hs
      have h₁ := y₁ ck hk nk ((r.evolution.box s h₀).mono (cap.caps.phase s h₀))
        (cap.caps.support s h₀) (t-s)
      simpa only [G',moment,eval,light,Pi.zero_apply,mul_zero,zero_add,tangential,pass] using h₁
    rw [l.2,intervalIntegral.integral_const,smul_eq_mul,sub_zero]
    exact add_le_add (mul_le_mul_of_nonneg_right
      ((ht.2.trans cap.caps.time).trans (le_abs_self S)) py) le_rfl
  have j₀ : (X₁ + Y₁) * scan A f K t ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left sm (by positivity : 0 ≤ X₁+Y₁)).trans ?_
    rw [← mul_div_assoc,mul_one]
    exact (div_le_one (by positivity : 0 < X₁ + Y₁ + 1)).mpr (le_add_of_nonneg_right zero_le_one)
  have c₀ := (abs_sub_abs_le_abs_sub _ _).trans d
  change |1/(4*π) * (∫ s in (0:ℝ)..t, ∫ w, F w s ∂sphereLaw)| ≤
    |1/(4*π)| * B + |1/(4*π)| * B * O
  rw [abs_mul,mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold B
  linarith only [j₀,c₀,a₁,jp,mul_nonneg (mul_nonneg (abs_nonneg S) py) jp]

end Tail
end Retarded

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
