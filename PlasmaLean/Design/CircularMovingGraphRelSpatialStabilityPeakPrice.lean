/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSource

/-! # A displacement bound for the normal light-cone term -/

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

structure TestKernel (K : Space → ℝ) : Prop where
  smooth : ContDiff ℝ 1 K
  compact : HasCompactSupport K
  unit : (∫ x, |K x|) ≤ 1

theorem TestKernel.int (v : TestKernel K) : Integrable K :=
  v.smooth.continuous.integrable_of_hasCompactSupport v.compact

structure Cover (_r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    (A X : ℝ) (y : Space) (F : Space × ℝ → ℝ) (t : ℝ) : Prop where
  law : Control F X
  pair : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
    Compared A (E k p u) (B k p D u) y s (f s) (fun x => F (x,s))

theorem Cover.prefix (v : Cover r A X y F t) (st : s ≤ t) : Cover r A X y F s :=
  ⟨v.law,ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right st) le_rfl) v.pair⟩

theorem split_ae {F H J : ℝ → ℝ} {N : ℝ} (pt : 0 ≤ t)
    (i : IntervalIntegrable H volume 0 t) (j : IntervalIntegrable J volume 0 t)
    (h : ∀ᵐ s ∂volume.restrict (Ioc 0 t), |F s| ≤ H s + N * J s) :
    |∫ s in (0:ℝ)..t, F s| ≤
      (∫ s in (0:ℝ)..t, H s) + N * (∫ s in (0:ℝ)..t, J s) := by
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add i (j.const_mul _),
    ← Real.norm_eq_abs,intervalIntegral.integral_of_le pt,intervalIntegral.integral_of_le pt]
  exact norm_integral_le_of_norm_le (i.add (j.const_mul N)).1
    (h.mono fun _ l => (Real.norm_eq_abs _).trans_le l)

theorem contribution_price (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (e : Smooth b)
    (cc : ∀ i, Continuous (c i)) (h : ∀ i, Measurable (rate i))
    (pa : 1 ≤ A) (sg : Sample.Singular A rate) (C S ρ : ℝ) :
    ∃ Z ≥ 0, ∀ L ≥ A, Sample.Singular L rate → ∀ (G : ℝ → Cell → Cell) (J : ℝ),
      ∃ W ≥ 0, ∀ {X : ℝ} {F : Space × ℝ → ℝ} {T M N P R δ d : ℝ} {a : Source q T ρ M N P G}
        {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field} {x₀ : Total}
        {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
        {r : Pulse a h m pm k p D δ R x₀ u₀ u f}, Tail.Budget r C d A L S J →
        ∀ {K K' : Space → ℝ} {y : Space}, TestKernel K → TestKernel K' →
        (∀ z, K' (z+y) = K z) → ∀ t ∈ Icc 0 T, Cover r A X y F t → ∀ w : Ray,
        |(∫ s in (0:ℝ)..t, contribution r K' t w c b s) -
          ∫ s in (0:ℝ)..t, contribution r K t w c b s| ≤
          Z + W * (∫ s in (0:ℝ)..t, alongRay K F t w s) := by
  obtain ⟨Y,py,z⟩ := source_price pm q e h pa sg C S ρ
  refine ⟨|S| * (Y+Y),by positivity,?_⟩
  intro L la sl G J
  obtain ⟨B₀,p₀,j⟩ := z L la sl G
  obtain ⟨U,pu,w⟩ := work_pair (A:=A) (h:=h) pm q e cc C L S J
  refine ⟨U+(B₀+B₀),by positivity,?_⟩
  intro X F T M N P R δ d a k p D x₀ u₀ u f r cap K K' y v v' eq t ht a₀ w₀
  rw [← intervalIntegral.integral_sub (contribution_int r e cc v'.smooth ht w₀)
    (contribution_int r e cc v.smooth ht w₀)]
  refine (split_ae (H:=fun _ => Y+Y) (N:=U+(B₀+B₀)) ht.1 intervalIntegrable_const
    (a₀.law.along v.smooth.continuous v.int t w₀) ?_).trans ?_
  · filter_upwards [a₀.pair,ae_restrict_mem measurableSet_Ioc] with s pair hs
    have inside := Icc_subset_Icc_right ht.2 (Ioc_subset_Icc_self hs)
    have st : |t-s| ≤ S := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
      exact (sub_le_self t hs.1.le).trans (ht.2.trans cap.caps.time)
    have price := a₀.law.probes pair v.smooth.continuous v.compact
      v'.smooth.continuous v'.compact eq ((t-s) • (w₀:Space))
    have a₁ := (j cap v.smooth v.compact v.unit t s inside st w₀).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left price.1 p₀) _)
    have a₂ := (j cap v'.smooth v'.compact v'.unit t s inside st w₀).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left price.2 p₀) _)
    have a₃ := w cap v.smooth v.compact v'.smooth eq t s inside st w₀ a₀.law pair
    rw [contribution,contribution,sub_sub_sub_comm]
    refine (abs_sub _ _).trans ((add_le_add a₃ ((abs_sub _ _).trans (add_le_add a₂ a₁))).trans_eq ?_)
    unfold alongRay
    ring
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  exact add_le_add (mul_le_mul_of_nonneg_right
    ((ht.2.trans cap.caps.time).trans (le_abs_self _)) (by positivity)) le_rfl

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
