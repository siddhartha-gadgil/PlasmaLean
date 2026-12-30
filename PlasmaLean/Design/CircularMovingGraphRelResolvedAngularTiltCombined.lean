/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltRotation

/-! # Cancellation before estimating the angular contribution -/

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

theorem Controlled.combined (test : Controlled m rate δ L S t K b c φ d)
    (j : Majorant A U V₀ d) (cap : Caps r C H L S)
    (ck : ContDiff ℝ 1 K) (hk : HasCompactSupport K) (nk : (∫ x, |K x|) ≤ 1)
    {s : ℝ} (hs : s ∈ Icc 0 T) (ds : |t-s| ≤ S) (w : Ray) :
    let W := Retarded.work m q (E k p u) (B k p D u) K t w c (multiplier m b w)
    let ψ := rayTest K t w (multiplier m b w)
    |moment W s (f s) + moment (φ w) s (f s) -
      moment ψ s ((multi h δ).generator 1 δ (f s))| ≤
    workCost S q * size k p u H s * (6 * |C| * U + V₀ * pass A f K t w s) := by
  intro W ψ
  obtain ⟨Z,cp,sup⟩ := r.support
  have off := (sup _ hs).mono fun _ j l => (j l).1
  have sw (i) : Continuous (W i) := by
    let y := stream m q (E k p u) (B k p D u) ψ
    have h₁ := (light_family test.symbol test.profile ck t).fixed w i
    have h₂ := (light_family (c:=0) (tangential_smooth pm test.symbol)
      (fun _ => continuous_const) ck t).fixed w i
    have h₃ : Continuous (y i) := stream_continuous pm q (E k p u) (B k p D u)
      (ray_smooth ck t w (normal_slot pm test.symbol w)) i
    exact ((h₁.sub h₂).sub h₃).congr fun z =>
      decomposition pm q _ _ test.symbol c ck t w i z
  have i := moment_int sw cp off
  have l := moment_int (test.family.fixed w) cp off
  have h0 := cap.support _ hs
  have v := rotation_int pm test.symbol h ck hk h0 δ t s w
  rw [(ray_adjoint pm test.symbol h ck hk h0 δ t s w).2]
  change |(∫ z, f s z * eval W s z ∂ν) + (∫ z, f s z * eval (φ w) s z ∂ν) -
    (∫ z, f s z * rotation m rate δ b K t s w z ∂ν)| ≤ _
  erw [← integral_add i l,← integral_sub (i.add l) v,← Real.norm_eq_abs]
  simp only [Pi.add_apply]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [← mul_add,← mul_sub]
  have y := j.scale (mul_nonneg (workCost_pos S q)
    (zero_le_one.trans (size_one k p u H s)))
  refine (y.split (Φ:=fun z => eval W s z + eval (φ w) s z -
    rotation m rate δ b K t s w z) (a:=(t-s) • (w:Space)) ck.continuous hk nk
    (box_abs ((r.evolution.box s hs).mono (cap.phase s hs))) h0
    (test.work pm q k p u cap.winding s ds w)).trans_eq ?_
  unfold pass
  ring


end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
