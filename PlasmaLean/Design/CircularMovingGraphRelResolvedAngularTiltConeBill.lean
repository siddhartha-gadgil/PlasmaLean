/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTangentBill

/-! # A transfer estimate for the light-cone test -/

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

def lowCost (S C ρ : ℝ) (q : Fin 6 → ℝ) : ℝ :=
  sphereLaw.real univ * (bulkCost S C ρ q + 2 * |S| * (6 * |C|))

theorem lowCost_nonneg (S C ρ : ℝ) (q : Fin 6 → ℝ) : 0 ≤ lowCost S C ρ q := by
  unfold lowCost bulkCost
  have := workCost_pos S q
  positivity

def bill (K : Space → ℝ) (f : ℝ → Total) (t : ℝ)
    (b : Symbol) (c : Profile) (φ : Ray → Weight) : ℝ :=
  ∫ w : Ray, (∫ s in (0:ℝ)..t, moment (light K t w c b) s (f s) +
    moment (φ w) s (f s)) ∂sphereLaw

theorem Controlled.cone (test : Controlled m rate δ L S t K b c φ d)
    (j : Majorant A U V₀ d) (cap : Budget r C H A L S J)
    {B₀ : ℝ} (src : SupportsTail G ρ B₀)
    (ck : ContDiff ℝ 1 K) (hk : HasCompactSupport K) (nk : (∫ x, |K x|) ≤ 1)
    (la : A ≤ L) (ht : t ∈ Icc 0 T) :
    |bill K f t b c φ| ≤
      lowCost S C ρ q * (1 + ∫ s in (0:ℝ)..t, size k p u H s) * U +
      (tailCost S J B₀ q + 1) * scan A f K t * V₀ := by
  let F (w : Ray) (s : ℝ) := moment (light K t w c b) s (f s) + moment (φ w) s (f s)
  let G' (w : Ray) (s : ℝ) := moment (light K t w 0 (tangential m b)) s (f s)
  let O := ∫ s in (0:ℝ)..t, size k p u H s
  have jp : 0 ≤ O := size_integral k p u H ht.1
  have i := interchange (F:=F) ((stopped_moments r (light_family test.symbol test.profile ck t)).add
    (stopped_moments r test.family)) ht
  have h₁ := interchange (F:=G') (stopped_moments r (light_family (c:=0)
    (tangential_smooth pm test.symbol) (fun _ => continuous_const) ck t)) ht
  have l := interchange (pass_cont r ck.continuous hk A t) ht
  let D := bulkCost S C ρ q * U * O + |S| * (6 * |C| * U)
  have diff : |bill K f t b c φ - ∫ w, (∫ s in (0:ℝ)..t, G' w s) ∂sphereLaw| ≤
      sphereLaw.real univ * D + tailCost S J B₀ q * V₀ * scan A f K t := by
    unfold bill
    erw [← integral_sub i.1 h₁.1,← Real.norm_eq_abs]
    have ii : Integrable (fun _ => D) sphereLaw := integrable_const _
    have v := l.1.const_mul (tailCost S J B₀ q * V₀)
    refine (norm_integral_le_of_norm_le (ii.add v) ?_).trans ?_
    · filter_upwards with w
      rw [Real.norm_eq_abs]
      exact test.normal_estimate j cap src ck hk nk la ht w
    rw [integral_add' ii v,integral_const,smul_eq_mul,integral_const_mul]
    exact le_rfl
  have z := (abs_sub_abs_le_abs_sub _ _).trans diff
  have h₂ : |∫ w, (∫ s in (0:ℝ)..t, G' w s) ∂sphereLaw| ≤
      |S| * (sphereLaw.real univ * (6 * |C| * U)) + V₀ * scan A f K t :=
    test.tangent_cost j cap ck hk nk ht
  have p₁ := j.left
  have p₂ : 0 ≤ bulkCost S C ρ q := by
    have := workCost_pos S q
    unfold bulkCost
    positivity
  have w : 0 ≤ sphereLaw.real univ * (bulkCost S C ρ q + 2 * |S| * (6 * |C|) * O) * U :=
    by positivity
  unfold lowCost
  dsimp only [D] at z
  change _ ≤ sphereLaw.real univ * _ * (1 + O) * U + _
  linarith only [z,h₂,w]


end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
