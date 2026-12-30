/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTen

/-! # A finite-dimensional compactification of two unbounded angular strengths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Resolved.Onset.Skew

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Space →L[ℝ] E} {C : Space →L[ℝ] E × E}
variable {e : Space} {w : E × E} {s t r ρ σ : ℝ}



/-- Mixture of two nonnegative angular strengths, with total strength
factored out. -/
def blend (σ : ℝ) (w : E × E) := σ • w.1 + (1-σ) • w.2

theorem blend_smul (a σ : ℝ) (w : E × E) :
    blend σ (a • w) = a • blend σ w := by
  simp only [blend,Prod.smul_fst,Prod.smul_snd,smul_add,smul_smul,mul_comm a]

/-- The finite case, pure scattering case, and the possible defect at
infinity. The last implication must allow an independent vector f. -/
structure Separated (A : Space →L[ℝ] E) (C : Space →L[ℝ] E × E) : Prop where
  finite : ∀ e : Space, ‖e‖ = 1 → ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
    A e + (s • (C e).1 + t • (C e).2) ≠ 0
  pure : ∀ f : Space, ∀ σ ∈ Icc (0:ℝ) 1, blend σ (C f) = 0 → C f = 0
  skew : ∀ e : Space, ‖e‖ = 1 → C e = 0 → ∀ f : Space, ∀ σ ∈ Icc (0:ℝ) 1,
    A e + blend σ (C f) ≠ 0

theorem separated_zero (h : Separated A C) (n : ‖e‖ = 1) (m : w ∈ C.toLinearMap.range)
    (i : σ ∈ Icc (0:ℝ) 1) (q : 0 ≤ r) (b : ρ ∈ Icc (0:ℝ) 1)
    (l : r + ‖w‖ = 1) (k : ρ • w = (r*(1-ρ)) • C e) :
    r • A e + blend σ w ≠ 0 := by
  intro j
  rcases q.eq_or_lt with z | p
  · obtain ⟨f,y⟩ := m
    change C f = w at y
    rw [← z,zero_smul,zero_add,← y] at j
    rw [← z,← y,h.pure f σ i j,norm_zero] at l
    norm_num at l
  rcases b.1.eq_or_lt with z | g
  · have x : C e = 0 := by
      rw [← z,zero_smul,sub_zero,mul_one] at k
      exact (smul_eq_zero.mp k.symm).resolve_left p.ne'
    obtain ⟨f,y⟩ := m
    change C f = w at y
    apply h.skew e n x (r⁻¹ • f) σ i
    rw [map_smul,y,blend_smul]
    simpa only [smul_add,inv_smul_smul₀ p.ne',smul_zero] using congrArg (r⁻¹ • ·) j
  let y := (1-ρ)/ρ
  have m₁ : 0 ≤ y := div_nonneg (sub_nonneg.mpr b.2) g.le
  have d : w = r • y • C e := by
    rw [← inv_smul_smul₀ g.ne' w,k,smul_smul,smul_smul]
    congr 1
    unfold y
    ring
  have u := h.finite e n (y*σ) (mul_nonneg m₁ i.1) (y*(1-σ))
    (mul_nonneg m₁ (sub_nonneg.mpr i.2))
  rw [d,blend_smul,blend_smul,← smul_add,blend,smul_add y,smul_smul,smul_smul] at j
  exact u ((smul_eq_zero.mp j).resolve_left p.ne')

end Resolved.Onset.Skew

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
