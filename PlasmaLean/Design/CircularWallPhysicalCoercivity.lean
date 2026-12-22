/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallRateShellEndpoints

/-! # Conditional coercivity and strict energy growth for physical paths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

theorem physical_coercivity (j : CurvedFace) {C : ℝ} (pc : 0 < C) :
    ∃ d : ℝ, 0 < d ∧
    ∀ (i : CurvedFace) (B h : ℝ), 0 < B → 0 < h → h < d →
    ∃ e K : ℝ, 0 < e ∧ 0 < K ∧
    ∀ (Ψ Χ : ℝ → Space ≃ₜ Space) (r E P L μ γ : ℝ) (u : ℝ → ThreeRegions γ),
    let f := j.normalSpeed Ψ
    let g := i.normalSpeed Χ
    let W := E + P + j.term f + i.term g
    0 < r → r < e → 0 ≤ E → 0 ≤ P →
    Tendsto (fun s => (u s).energy L μ / s^2) (𝓝[≠] 0) (𝓝 W) →
    i.Pairings (i.density g) B E 0 r →
    j.Pairings (j.density f) C E (i.mass (i.density g)) h →
    let A := halfCost (j.coefficients (j.density f)) + halfCost (i.coefficients (i.density g))
    E/2 + P ≤ W ∧ A ≤ K*W ∧
      (0 < E ∨ 0 < P ∨ 0 < A → ∀ᶠ s in 𝓝[≠] (0:ℝ), W/2*s^2 < (u s).energy L μ) := by
  obtain ⟨d,pd,get⟩ := curved_energy j pc
  refine ⟨d,pd,?_⟩
  intro i B h pb ph hd
  obtain ⟨e,K,pe,pk,go⟩ := get i B h pb ph hd
  refine ⟨e,K,pe,pk,?_⟩
  intro Ψ Χ r E P L μ γ u f g W pr re he hp lim out inside A
  obtain ⟨a,b⟩ := go f g r E P pr re he hp out inside
  change E/2 + P ≤ W at a
  change A ≤ K*W at b
  refine ⟨a,b,?_⟩
  intro pos
  have pw : 0 < W := by
    rcases pos with p|p|p
    · linarith
    · linarith
    exact pos_of_mul_pos_right (p.trans_le b) pk.le
  filter_upwards [lim.eventually (lt_mem_nhds (half_lt_self pw)),self_mem_nhdsWithin]
    with s hs ne
  exact (lt_div_iff₀ (sq_pos_of_ne_zero (show s ≠ 0 from ne))).mp hs

end Persist

end PlasmaLean.Circular.Construction.Flow
