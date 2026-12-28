/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakNormal

/-! # Spherical tangential terms under the same detector displacement -/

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


theorem Cover.scans {r : Pulse a h m pm k p D δ R x₀ u₀ u f}
    (v : TestKernel K) (v' : TestKernel K') (eq : ∀ z, K' (z+y) = K z)
    (ht : t ∈ Icc 0 T) (a₀ : Cover r A X y F t) :
    scan A f K t ≤ spread K F t ∧ scan A f K' t ≤ spread K F t := by
  have h (w : Ray) := a₀.law.along v.smooth.continuous v.int t w
  have i := (a₀.law.cones v.int ht.1).1
  have u := pass_cont r v.smooth.continuous v.compact A t
  have u' := pass_cont r v'.smooth.continuous v'.compact A t
  constructor
  · apply integral_mono_ae (interchange u ht).1 i
    filter_upwards with w
    rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
    apply integral_mono_ae (Retarded.along u ht w).1 (h w).1
    filter_upwards [a₀.pair] with s b
    exact (a₀.law.probes b v.smooth.continuous v.compact
      v'.smooth.continuous v'.compact eq _).1
  apply integral_mono_ae (interchange u' ht).1 i
  filter_upwards with w
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
  apply integral_mono_ae (Retarded.along u' ht w).1 (h w).1
  filter_upwards [a₀.pair] with s b
  exact (a₀.law.probes b v.smooth.continuous v.compact
    v'.smooth.continuous v'.compact eq _).2

theorem tangent_price (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (e : Smooth b)
    (h : ∀ i, Measurable (rate i)) (C A S : ℝ) :
    ∃ Z ≥ 0, ∀ L, ∃ W ≥ 0, ∀ {T ρ M N P R δ d J : ℝ} {G : ℝ → Cell → Cell}
        {a : Source q T ρ M N P G} {k : MaxwellGroup.Kernel} {p : 0 ≤ T}
        {D : Flight.Field} {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T}
        {f : ℝ → Total} {r : Pulse a h m pm k p D δ R x₀ u₀ u f},
        Tail.Budget r C d A L S J →
        ∀ {K : Space → ℝ}, TestKernel K → ∀ t ∈ Icc 0 T,
        |lightCone K t 0 (tangential m b) f| ≤ Z + W * scan A f K t := by
  obtain ⟨Y,py,j⟩ := Tail.tangent_uniform pm e C A
  refine ⟨|S| * Y,by positivity,?_⟩
  intro L
  obtain ⟨W,pw,bnd⟩ := j L
  refine ⟨W,pw,?_⟩
  intro T ρ M N P R δ d J G a k p D x₀ u₀ u f r cap K v t ht
  have ct := pass_cont r v.smooth.continuous v.compact A t
  have l := interchange ct ht
  refine (split_time (H:=fun _ => Y) (N:=W) ht.1 intervalIntegrable_const
    (radial_int ct ht) ?_).trans ?_
  · intro s hs
    have h₀ : s ∈ Icc 0 T := Icc_subset_Icc_right ht.2 hs
    have h₁ := bnd v.smooth v.compact v.unit ((r.evolution.box s h₀).mono (cap.caps.phase s h₀))
      (cap.caps.support s h₀) (t-s)
    simpa only [moment,eval,light,Pi.zero_apply,mul_zero,zero_add,tangential,pass] using h₁
  rw [l.2,intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  exact add_le_add (mul_le_mul_of_nonneg_right
    ((ht.2.trans cap.caps.time).trans (le_abs_self S)) py) le_rfl

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
