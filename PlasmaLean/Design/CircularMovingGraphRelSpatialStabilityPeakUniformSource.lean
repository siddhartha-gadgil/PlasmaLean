/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakAngularPair

/-! # Collision and reaction terms with a price independent of the rate law -/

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

namespace Timelike

open Tail

variable {m q : Fin 6 → ℝ} {b : Symbol} {c : Profile}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field} {T t s A C L S X U J : ℝ}
    {K : Space → ℝ} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u : History T}
    {F : Space × ℝ → ℝ} {f : ℝ → Total} {g : Total} {y : Space}
    {rate : Fin 6 → ℝ → ℝ}

variable {ρ M N P R δ d : ℝ} {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
    {h : ∀ i, Measurable (rate i)} {x₀ : Total} {u₀ : MaxwellGroup.State}
    {r : Pulse a h m pm k p D δ R x₀ u₀ u f}
    {K' : Space → ℝ}


open RelJump

theorem uniform_contribution (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (e : Smooth b)
    (cc : ∀ i, Continuous (c i)) (C S ρ : ℝ) :
    ∃ Z ≥ 0, ∀ {rate : Fin 6 → ℝ → ℝ} (h : ∀ i, Measurable (rate i)),
    ∀ L, Sample.Singular L rate → ∀ (G : ℝ → Cell → Cell) (J : ℝ),
      ∃ W ≥ 0, ∀ {X : ℝ} {F : Space × ℝ → ℝ} {T M N P R δ d : ℝ} {a : Source q T ρ M N P G}
        {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field} {x₀ : Total}
        {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
        {r : Pulse a h m pm k p D δ R x₀ u₀ u f}, Tail.Budget r C d A L S J →
        ∀ {K K' : Space → ℝ} {y : Space}, TestKernel K → TestKernel K' →
        (∀ z, K' (z+y) = K z) → ∀ t ∈ Icc 0 T, Cover r A X y F t → ∀ w : Ray,
        |(∫ s in (0:ℝ)..t, contribution r K' t w c b s) -
          ∫ s in (0:ℝ)..t, contribution r K t w c b s| ≤
          Z + W * (∫ s in (0:ℝ)..t, alongRay K F t w s) := by
  obtain ⟨Y,py,z⟩ := Tail.ray_uniform pm e (C + |ρ| * C) A S
  refine ⟨|S| * (Y+Y+1),by positivity,?_⟩
  intro rate h L sl G J
  obtain ⟨B,pb,j⟩ := source_uniform G ρ
  obtain ⟨B₁,p₁,h₁⟩ := z L
  obtain ⟨W,pw,g⟩ := angular_pair pm e h sl C S zero_lt_one
  obtain ⟨U,pu,w⟩ := work_pair (A:=A) (h:=h) pm q e cc C L S J
  refine ⟨U+(B₁*B+B₁*B+W),by positivity,?_⟩
  intro X F T M N P R δ d a k p D x₀ u₀ u f r cap K K' y v v' eq t ht a₀ w₀
  rw [← intervalIntegral.integral_sub (contribution_int r e cc v'.smooth ht w₀)
    (contribution_int r e cc v.smooth ht w₀)]
  refine (split_ae (H:=fun _ => Y+Y+1) (N:=U+(B₁*B+B₁*B+W)) ht.1 intervalIntegrable_const
    (a₀.law.along v.smooth.continuous v.int t w₀) ?_).trans ?_
  · filter_upwards [a₀.pair,ae_restrict_mem measurableSet_Ioc] with s pair hs
    have inside := Icc_subset_Icc_right ht.2 (Ioc_subset_Icc_self hs)
    have st : |t-s| ≤ S := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
      exact (sub_le_self t hs.1.le).trans (ht.2.trans cap.caps.time)
    have price := a₀.law.probes pair v.smooth.continuous v.compact
      v'.smooth.continuous v'.compact eq ((t-s) • (w₀:Space))
    have box := (r.evolution.box s inside).mono (cap.caps.phase s inside)
    have ang := g a₀.law pair box (cap.caps.support s inside) v v' eq cap.caps.step st w₀
    obtain ⟨c₀,o⟩ := cap.caps.signed inside
    have m₀ {K : Space → ℝ} (w : TestKernel K) :=
      probe_mono (j a cap.threshold inside (f s)) w.smooth.continuous w.compact
        ((t-s) • (w₀:Space))
    have a₁ := (h₁ v.smooth v.compact v.unit c₀ o t s st w₀).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left ((m₀ v).trans
        (mul_le_mul_of_nonneg_left price.1 pb)) p₁) _)
    have a₂ := (h₁ v'.smooth v'.compact v'.unit c₀ o t s st w₀).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left ((m₀ v').trans
        (mul_le_mul_of_nonneg_left price.2 pb)) p₁) _)
    have a₃ := w cap v.smooth v.compact v'.smooth eq t s inside st w₀ a₀.law pair
    rw [contribution,contribution,sub_sub_sub_comm,
      cap.caps.net e v'.smooth v'.compact inside,cap.caps.net e v.smooth v.compact inside,
      add_sub_add_comm]
    have a₄ := (abs_sub _ _).trans (add_le_add a₂ a₁)
    refine (abs_sub _ _).trans ((add_le_add a₃ ((abs_add_le _ _).trans (add_le_add a₄ ang))).trans_eq ?_)
    unfold alongRay
    ring
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  exact add_le_add (mul_le_mul_of_nonneg_right
    ((ht.2.trans cap.caps.time).trans (le_abs_self _)) (by positivity)) le_rfl

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
