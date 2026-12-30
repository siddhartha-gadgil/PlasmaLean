/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltAugmented

/-! # Separate the angular costs on the two momentum regions -/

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

def bulkCost (S C ρ : ℝ) (q : Fin 6 → ℝ) :=
  workCost S q * (6 * |C|) + |S| * (6 * |C + |ρ| * C|)

def tailCost (S J B : ℝ) (q : Fin 6 → ℝ) :=
  workCost S q * |J| + |S| * B

def SupportsTail (G : ℝ → Cell → Cell) (ρ B : ℝ) : Prop :=
  ∀ {q : Fin 6 → ℝ} {T M N P A s : ℝ}
      (a : Source q T ρ M N P G), P ≤ A → s ∈ Icc 0 T → ∀ f : Total,
      ∀ᵐ x, mass A (a.spatial s f - ρ • f) x ≤ B * mass A f x

theorem Controlled.point (test : Controlled m rate δ L S t K b c φ d)
    (j : Majorant A U V₀ d) (cap : Budget r C H A L S J)
    {B₀ : ℝ} (src : SupportsTail G ρ B₀)
    (ck : ContDiff ℝ 1 K) (hk : HasCompactSupport K) (nk : (∫ x, |K x|) ≤ 1)
    {s : ℝ} (hs : s ∈ Icc 0 T) (ds : |t-s| ≤ S) (w : Ray) :
    let W := Retarded.work m q (E k p u) (B k p D u) K t w c (multiplier m b w)
    let ψ := rayTest K t w (multiplier m b w)
    |moment W s (f s) + moment (φ w) s (f s) - moment ψ s (a.net h δ s (f s))| ≤
    bulkCost S C ρ q * U * size k p u H s + tailCost S J B₀ q * V₀ * pass A f K t w s := by
  intro W ψ
  have x := test.combined j cap.caps ck hk nk hs ds w
  obtain ⟨u₁,u₂⟩ := cap.caps.signed hs
  have y := test.ray_cost j ck hk nk u₁ u₂ ds w
  have z := probe_mono (src a cap.threshold hs (f s)) ck.continuous hk ((t-s) • (w:Space))
  rw [cap.caps.net test.symbol ck hk hs t w,add_comm (moment ψ s (a.spatial s (f s) - ρ • f s)),
    ← sub_sub]
  refine (abs_sub ..).trans ((add_le_add x y).trans ?_)
  have pn := j.nonneg
  have pu := j.left
  have pw := workCost_pos S q
  have l := mul_le_mul_of_nonneg_left z (mul_nonneg (abs_nonneg S) pn)
  have g := le_mul_of_one_le_right (show 0 ≤ |S| * (6 * |C + |ρ| * C|) * U by positivity)
    (size_one k p u H s)
  have m := mul_le_mul_of_nonneg_right ((cap.fixed s hs).trans (le_abs_self J))
    (mul_nonneg (mul_nonneg pw pn) (probe_nonneg A (f s) K ((t-s) • (w:Space))))
  unfold bulkCost tailCost pass
  linarith only [l,g,m]


end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
