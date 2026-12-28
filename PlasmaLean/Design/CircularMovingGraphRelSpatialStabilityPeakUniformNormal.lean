/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakUniformSource

/-! # Normal and tangential prices before the angular law -/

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

theorem uniform_normal (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (e : Smooth b)
    (cc : ∀ i, Continuous (c i)) (C S ρ : ℝ) :
    ∃ Z ≥ 0, ∀ {rate : Fin 6 → ℝ → ℝ} (h : ∀ i, Measurable (rate i)),
    ∀ L, Sample.Singular L rate → ∀ (G : ℝ → Cell → Cell) (J : ℝ),
      ∃ W ≥ 0, ∀ {X : ℝ} {F : Space × ℝ → ℝ} {T M N P R δ d : ℝ} {a : Source q T ρ M N P G}
        {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field} {x₀ : Total}
        {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
        {r : Pulse a h m pm k p D δ R x₀ u₀ u f}, Tail.Budget r C d A L S J →
        ∀ {K K' : Space → ℝ} {y : Space}, TestKernel K → TestKernel K' →
        (∀ z, K' (z+y) = K z) → ∀ t ∈ Icc 0 T, Cover r A X y F t →
        |normalPart K' t m c b f - normalPart K t m c b f| ≤ Z + W * spread K F t := by
  obtain ⟨Y,py,j⟩ := uniform_contribution pm q e cc (A:=A) C S ρ
  obtain ⟨B₀,p₀,z⟩ := Retarded.ray_uniform pm e C A S
  refine ⟨sphereLaw.real univ * (Y + (B₀+B₀)),by positivity,?_⟩
  intro rate h L sl G J
  obtain ⟨W,pw,bnd⟩ := j h L sl G J
  refine ⟨W,pw,?_⟩
  intro X F T M N P R δ d a k p D x₀ u₀ u f r cap K K' y v v' eq t ht a₀
  have x₁ := normal_int r e cc v.smooth ht
  have x₂ := normal_int r e cc v'.smooth ht
  rw [x₁.2,x₂.2,← integral_sub x₂.1 x₁.1,← Real.norm_eq_abs]
  have i : Integrable (fun _ => Y + (B₀+B₀)) sphereLaw := integrable_const _
  have l := (a₀.law.cones v.int ht.1).1.const_mul W
  refine (norm_integral_le_of_norm_le (i.add l) ?_).trans ?_
  · filter_upwards with w
    have st : |t-0| ≤ S := by
      rw [sub_zero,abs_of_nonneg ht.1]
      exact ht.2.trans cap.caps.time
    have a₁ := z v.int v.unit cap.launch cap.initial _ _ st w
    have a₂ := z v'.int v'.unit cap.launch cap.initial _ _ st w
    have a₃ := bnd cap v v' eq t ht a₀ w
    simp only [Real.norm_eq_abs,Pi.add_apply,rayPart,line]
    rw [balance r e cc v'.smooth ht w,balance r e cc v.smooth ht w,sub_sub_sub_comm]
    refine (abs_sub _ _).trans ((add_le_add a₃ ((abs_sub _ _).trans (add_le_add a₂ a₁))).trans_eq ?_)
    exact add_right_comm _ _ _
  rw [integral_add' i l,integral_const,smul_eq_mul,integral_const_mul]
  exact le_rfl

theorem uniform_tangent (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (e : Smooth b)
    (C A S : ℝ) :
    ∃ Z ≥ 0, ∀ {rate : Fin 6 → ℝ → ℝ} (h : ∀ i, Measurable (rate i)),
    ∀ L, ∃ W ≥ 0, ∀ {T ρ M N P R δ d J : ℝ} {G : ℝ → Cell → Cell}
        {a : Source q T ρ M N P G} {k : MaxwellGroup.Kernel} {p : 0 ≤ T}
        {D : Flight.Field} {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T}
        {f : ℝ → Total} {r : Pulse a h m pm k p D δ R x₀ u₀ u f},
        Tail.Budget r C d A L S J →
        ∀ {K : Space → ℝ}, TestKernel K → ∀ t ∈ Icc 0 T,
        |lightCone K t 0 (tangential m b) f| ≤ Z + W * scan A f K t := by
  obtain ⟨Y,py,j⟩ := Tail.tangent_uniform pm e C A
  refine ⟨|S| * Y,by positivity,?_⟩
  intro rate h L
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
