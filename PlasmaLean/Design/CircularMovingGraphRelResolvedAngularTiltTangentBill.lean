/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltNormalBill
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailCone

/-! # Paying for angular integration by parts with the same majorant -/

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

namespace Tilt

open RelJump

open Tail

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    {r : Pulse a h m pm k p D δ R x₀ u₀ u f}
    {A L C U V₀ H S J t : ℝ} {K : Space → ℝ} {d : Space → ℝ}
    {b : Symbol} {c : Profile} {φ : Ray → Weight}

theorem Controlled.tangent_price (test : Controlled m rate δ L S t K b c φ d)
    (pm : ∀ i, 0 < m i) (j : Majorant A U V₀ d)
    (ck : ContDiff ℝ 1 K) (hk : HasCompactSupport K) (nk : (∫ x, |K x|) ≤ 1)
    {g : Total} (box : Box C g) (off : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → g z = 0)
    (v : ℝ) :
    |∫ w : Ray, ∫ z : Phase, g z * (v *
      fderiv ℝ K (z.1-v • (w:Space)) (tangent m b z.2.1 z.2.2 w)) ∂ν ∂sphereLaw| ≤
        sphereLaw.real univ * (6 * |C| * U) + V₀ * ∫ w : Ray, probe A g K (v • (w:Space)) ∂sphereLaw := by
  rw [tangent_phase_parts pm test.symbol ck hk off v,abs_neg,← Real.norm_eq_abs]
  have q := (on_sphere ck.continuous hk A g v).const_mul V₀
  have l : Integrable (fun _ => 6 * |C| * U) sphereLaw := integrable_const _
  refine (norm_integral_le_of_norm_le (l.add q) ?_).trans ?_
  · filter_upwards with w
    refine (norm_integral_le_integral_norm _).trans ?_
    refine j.split ck.continuous hk nk (box_abs box) off ?_
    intro z nz h
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (test.bound _ _ _ nz h).2.2 (abs_nonneg _)
  rw [integral_add' l q,integral_const,smul_eq_mul,integral_const_mul]

theorem Controlled.tangent_cost (test : Controlled m rate δ L S t K b c φ d)
    (j : Majorant A U V₀ d) (cap : Budget r C H A L S J)
    (ck : ContDiff ℝ 1 K) (hk : HasCompactSupport K) (nk : (∫ x, |K x|) ≤ 1)
    (ht : t ∈ Icc 0 T) :
    |∫ w : Ray, (∫ s in (0:ℝ)..t, moment (light K t w 0 (tangential m b)) s (f s)) ∂sphereLaw| ≤
    |S| * (sphereLaw.real univ * (6 * |C| * U)) + V₀ * scan A f K t := by
  have ct := pass_cont r ck.continuous hk A t
  rw [← (interchange (stopped_moments r (light_family (c:=0)
    (tangential_smooth pm test.symbol) (fun _ => continuous_const) ck t)) ht).2]
  refine (split_time (H:=fun _ => sphereLaw.real univ * (6 * |C| * U)) (N:=V₀) ht.1
    intervalIntegrable_const (radial_int ct ht) ?_).trans ?_
  · intro s hs
    have h₀ : s ∈ Icc 0 T := Icc_subset_Icc_right ht.2 hs
    have h₁ := test.tangent_price pm j ck hk nk ((r.evolution.box s h₀).mono (cap.caps.phase s h₀))
      (cap.caps.support s h₀) (t-s)
    simpa only [moment,eval,light,Pi.zero_apply,mul_zero,zero_add,tangential,pass] using h₁
  rw [(interchange ct ht).2,intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  have := j.left
  exact add_le_add (mul_le_mul_of_nonneg_right
    ((ht.2.trans cap.caps.time).trans (le_abs_self S)) (by positivity)) le_rfl


end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
