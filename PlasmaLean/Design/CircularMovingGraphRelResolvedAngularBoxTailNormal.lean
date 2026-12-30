/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailNormal
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularBoxTailAngular

/-! # Time integration with a uniform low momentum contribution -/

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


variable {m : Fin 6 → ℝ} {b : Symbol} {c : Profile} {rate : Fin 6 → ℝ → ℝ} {A : ℝ}

theorem normal_box (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (e : Smooth b)
    (cc : ∀ i, Continuous (c i)) (U : ℝ) (pa : 1 ≤ A) (C H S ρ : ℝ) :
    ∃ X ≥ 0, ∀ L ≥ A, ∀ (G : ℝ → Cell → Cell) (J : ℝ),
      ∃ B ≥ 0, ∀ {α : Fin 6 → ℝ} (_ha : ∀ i, α i ∈ Icc (0:ℝ) U)
      {rate : Fin 6 → ℝ → ℝ} (_law : rate = fun i t => α i / t^3)
      (h : ∀ i, Measurable (rate i)), ∀ {T M N P R δ : ℝ} {a : Source q T ρ M N P G}
        {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field} {x₀ : Total}
        {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
        {r : Pulse a h m pm k p D δ R x₀ u₀ u f}, Budget r C H A L S J →
        ∀ {K : Space → ℝ}, ContDiff ℝ 1 K → HasCompactSupport K →
        (∫ x, |K x|) ≤ 1 → ∀ t ∈ Icc 0 T, ∀ w : Ray,
        |(∫ s in (0:ℝ)..t, moment (light K t w c b) s (f s)) -
          ∫ s in (0:ℝ)..t, moment (light K t w 0 (tangential m b)) s (f s)| ≤
        X + X * (∫ s in (0:ℝ)..t, size k p u H s) +
          B * (∫ s in (0:ℝ)..t, pass A f K t w s) := by
  obtain ⟨X,px,x⟩ := Retarded.ray_uniform pm e C A S
  obtain ⟨Y,py,y⟩ := ray_uniform pm e (C + |ρ| * C) A S
  obtain ⟨Z,pz,z⟩ := angular_box pm e U pa C S
  obtain ⟨W,pw,v⟩ := work_uniform pm q e cc C A S
  let U := X + (W + (Y+Z))
  have pu : 0 ≤ U := by unfold U; positivity
  refine ⟨U,pu,?_⟩
  intro L la G J
  obtain ⟨B₀,p₀,j⟩ := source_uniform G ρ
  obtain ⟨Y₁,py₁,y₁⟩ := y L
  obtain ⟨Z₁,pz₁,z₁⟩ := z L la
  obtain ⟨W₁,pw₁,v₁⟩ := v L la
  let B := W₁ * |J| + (Y₁ * B₀ + Z₁)
  refine ⟨B,by unfold B; positivity,?_⟩
  intro α ha rate law h T M N P R δ a k p D x₀ u₀ u f r d K ck hk nk t ht w
  have ik : Integrable K := ck.continuous.integrable_of_hasCompactSupport hk
  have cap := d.caps
  have box (s) (hs : s ∈ Icc 0 T) := (r.evolution.box _ hs).mono (cap.phase _ hs)
  rw [balance r e cc ck ht w,add_assoc U,add_comm U]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [← intervalIntegral.integral_const_mul]
    refine split_time ht.1 (IntervalIntegrable.const_mul (size_cont k p u H |>.intervalIntegrable _ _) _)
      (along (pass_cont r ck.continuous hk A t) ht w) ?_
    intro s hs
    have h₀ : s ∈ Icc 0 T := Icc_subset_Icc_right ht.2 hs
    have ds : |t-s| ≤ S := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
      exact (sub_le_self t hs.1).trans (ht.2.trans cap.time)
    obtain ⟨c₀,o⟩ := cap.signed h₀
    have a₁ := y₁ ck hk nk c₀ o t s ds w
    have a₂ := z₁ ha law h ck hk nk (box _ h₀) (cap.support _ h₀) cap.step t s ds w
    have a₃ := v₁ ck hk nk (box _ h₀) (cap.support _ h₀) k p u cap.winding t s ds w
    have jj := probe_mono (j a d.threshold h₀ (f s)) ck.continuous hk ((t-s) • (w:Space))
    have bz := a₁.trans (add_le_add_right (mul_le_mul_of_nonneg_left jj py₁) _)
    rw [cap.net e ck hk h₀ t w]
    refine (abs_sub _ _).trans (le_trans (add_le_add a₃
      ((abs_add_le _ _).trans (add_le_add bz a₂))) ?_)
    have m₀ := size_one k p u H s
    have h₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((d.fixed s h₀).trans (le_abs_self J)) pw₁)
      (probe_nonneg A (f s) K ((t-s) • (w:Space)))
    dsimp only [pass,U,B]
    linarith only [h₁,mul_nonneg px (zero_le_one.trans m₀),
      le_mul_of_one_le_right py m₀,le_mul_of_one_le_right pz m₀]
  refine (x ik nk d.launch d.initial t 0 ?_ w).trans
    (le_add_of_nonneg_right (by positivity))
  rw [sub_zero,abs_of_nonneg ht.1]
  exact ht.2.trans cap.time

end Tail
end Retarded

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
