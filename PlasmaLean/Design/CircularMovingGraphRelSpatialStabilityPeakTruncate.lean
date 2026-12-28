/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakChargedFamily

/-! # An integrable angular multiplier has an arbitrarily cheap tail -/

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

variable {E₀ : Species.Momentum → ℝ}

theorem split_multiplier (i : Integrable E₀ Species.μ) (p : ∀ z, 0 ≤ E₀ z)
    (m : Measurable E₀) (C : ℝ) {d : ℝ} (pd : 0 < d) :
    ∃ W ≥ (0:ℝ), ∃ H : Species.Momentum → ℝ,
      Integrable H Species.μ ∧ (∀ z, 0 ≤ H z) ∧ (∫ z, H z ∂Species.μ) ≤ d ∧
      ∀ z : Species.Momentum, ∀ a ∈ Icc 0 |C|, a * E₀ z ≤ H z + W * a := by
  let F := fun (W : ℝ) => {z | W < E₀ z}.indicator (fun z => |C| * E₀ z)
  have iw (W) : Integrable (F W) Species.μ :=
    (i.const_mul _).indicator (measurableSet_lt measurable_const m)
  have q (W z) : 0 ≤ F W z := indicator_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (p _)) _
  have t : Tendsto (fun W : ℝ => ∫ z, F W z ∂Species.μ) atTop (𝓝 0) := by
    rw [← integral_zero Species.Momentum ℝ (μ:=Species.μ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun z => |C| * E₀ z)
      (Eventually.of_forall (fun W => (iw W).aestronglyMeasurable)) ?_ (i.const_mul _) ?_
    · filter_upwards with W
      filter_upwards with z
      rw [Real.norm_of_nonneg (q W z)]
      exact indicator_le_self' (fun _ _ => mul_nonneg (abs_nonneg _) (p _)) _
    filter_upwards with z
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (E₀ z)] with W h
    exact (indicator_of_notMem (show z ∉ {y | W < E₀ y} from not_lt.mpr h) _).symm
  obtain ⟨W,u,h⟩ := ((eventually_ge_atTop (0:ℝ)).and (t.eventually_lt_const pd)).exists
  refine ⟨W,u,F W,iw W,q W,h.le,?_⟩
  intro z a ha
  by_cases b : W < E₀ z
  · rw [show F W z = |C| * E₀ z by simp [F,b]]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ha.2 (p _)) (mul_nonneg u ha.1)
  exact le_add_of_nonneg_of_le (q _ _) (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (not_lt.mp b) ha.1)

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
