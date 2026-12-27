/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedCaps
public import PlasmaLean.Design.CircularMovingGraphRelRetardedBalance

/-! # The time integral along a single null ray -/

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

variable {m : Fin 6 → ℝ} {b : Symbol} {c : Profile} {rate : Fin 6 → ℝ → ℝ} {L : ℝ}

theorem from_zero {t : ℝ} {f g : ℝ → ℝ} (ht : 0 ≤ t) (cg : Continuous g)
    (b : ∀ s ∈ Icc 0 t, |f s| ≤ g s) :
    |∫ s in (0:ℝ)..t, f s| ≤ ∫ s in (0:ℝ)..t, g s := by
  rw [← Real.norm_eq_abs,intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
  apply norm_integral_le_of_norm_le (cg.intervalIntegrable 0 t).1
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
  exact (Real.norm_eq_abs _).trans_le (b s (Ioc_subset_Icc_self h))

theorem normal_uniform (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (e : Smooth b)
    (cc : ∀ i, Continuous (c i)) (h : ∀ i, Measurable (rate i))
    (sg : Sample.Singular L rate) (C H S ρ : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {T M N P R δ : ℝ} {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
        {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field} {x₀ : Total}
        {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
        {r : Pulse a h m pm k p D δ R x₀ u₀ u f}, Caps r C H L S →
        ∀ {K : Space → ℝ}, ContDiff ℝ 1 K → HasCompactSupport K →
        (∫ x, |K x|) ≤ 1 → ∀ t ∈ Icc 0 T, ∀ w : Ray,
        |(∫ s in (0:ℝ)..t, moment (light K t w c b) s (f s)) -
          ∫ s in (0:ℝ)..t, moment (light K t w 0 (tangential m b)) s (f s)| ≤
        A + A * ∫ s in (0:ℝ)..t, size k p u H s := by
  obtain ⟨X,px,x⟩ := ray_uniform pm e C L S
  obtain ⟨Y,py,y⟩ := ray_uniform pm e (C + |ρ| * C) L S
  obtain ⟨Z,pz,z⟩ := angular_uniform pm e h sg C S
  obtain ⟨W,pw,v⟩ := work_uniform pm q e cc C L S
  let A := X + (W + (Y+Z))
  have pa : 0 ≤ A := by unfold A; positivity
  refine ⟨A,pa,?_⟩
  intro T M N P R δ G a k p D x₀ u₀ u f r cap K ck hk nk t ht w
  have ik : Integrable K := ck.continuous.integrable_of_hasCompactSupport hk
  have box (s) (hs : s ∈ Icc 0 T) := (r.evolution.box _ hs).mono (cap.phase _ hs)
  rw [balance r e cc ck ht w,add_comm A]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [← intervalIntegral.integral_const_mul]
    apply from_zero ht.1 (continuous_const.mul (size_cont k p u H))
    intro s hs
    have h₀ : s ∈ Icc 0 T := Icc_subset_Icc_right ht.2 hs
    have d : |t-s| ≤ S := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
      exact (sub_le_self t hs.1).trans (ht.2.trans cap.time)
    obtain ⟨c₀,o⟩ := cap.signed h₀
    have a₁ := y ik nk c₀ o t s d w
    have a₂ := z ck hk nk (box _ h₀) (cap.support _ h₀) cap.step t s d w
    have a₃ := v ik nk (box _ h₀) (cap.support _ h₀) k p u cap.winding t s d w
    rw [cap.net e ck hk h₀ t w]
    refine (abs_sub _ _).trans (le_trans (add_le_add a₃
      ((abs_add_le _ _).trans (add_le_add a₁ a₂))) ?_)
    have j := size_one k p u H s
    simp only [Pi.mul_apply]
    nlinarith [mul_nonneg px (zero_le_one.trans j)]
  rw [← r.initial]
  have b₀ := box 0 ⟨le_rfl,p⟩
  refine (x ik nk ?_ (cap.support 0 ⟨le_rfl,p⟩) t 0 ?_ w).trans
    (le_add_of_nonneg_right (by positivity))
  · filter_upwards [b₀] with a ha
    rw [Real.norm_of_nonneg ha.1]
    exact ha.2
  rw [sub_zero,abs_of_nonneg ht.1]
  exact ht.2.trans cap.time

end Retarded

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
