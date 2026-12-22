/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallComparison

/-! # Pathwise growth of the original three-region energy -/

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

theorem path_energy (i : CurvedFace) {C : ℝ} (pc : 0 < C) :
    ∃ d : ℝ, 0 < d ∧
    ∀ (o : CurvedFace) (L h : ℝ), 0 < L → 0 < h → h < d →
    ∃ e K : ℝ, 0 < e ∧ 0 < K ∧
    ∀ (m : i.Motion) (n : o.Motion) (r E P : ℝ) (γ A μ : ℝ) (u : ℝ → ThreeRegions γ),
    1 < γ → 0 < A → 0 < μ → (∀ᶠ s in 𝓝[≠] (0:ℝ), (u s).Sweeps m n A μ s) →
    0 < r → r < e → 0 ≤ E → 0 ≤ P →
    Tendsto (fun s => (u s).bulk A μ / s^2) (𝓝[≠] 0) (𝓝 (E+P)) →
    let f := i.density m.displacement
    let g := o.density n.displacement
    o.Pairings g L E 0 r → i.Pairings f C E (o.mass g) h →
    let Δ := fun s => (u s).energy A μ
    ∃ W : ℝ, Tendsto (fun s => Δ s / s^2) (𝓝[≠] 0) (𝓝 W) ∧
      E/2 + P ≤ W ∧
      halfCost (i.coefficients f) + halfCost (o.coefficients g) ≤ K*W ∧
      (0 < E + P → ∀ᶠ s in 𝓝[≠] (0:ℝ), (E/4+P/2)*s^2 < Δ s) := by
  obtain ⟨d,pd,get⟩ := motion_energy i pc
  refine ⟨d,pd,?_⟩
  intro o L h pl ph hd
  obtain ⟨e,K,pe,pk,go⟩ := get o L h pl ph hd
  refine ⟨e,K,pe,pk,?_⟩
  intro m n r E P γ A μ u _ pa _ sw pr re he hp lim f g out inside Δ
  obtain ⟨W,t,lo,cost,pos⟩ := go m n r E P (fun s => (u s).bulk A μ)
    pr re he hp lim out inside
  refine ⟨W,t.congr' ?_,lo,cost,?_⟩
  · filter_upwards [sw] with s hs
    unfold Δ
    rw [(u s).comparison m n pa hs]
  · intro hpos
    filter_upwards [sw,pos hpos] with s hs b
    unfold Δ
    rw [(u s).comparison m n pa hs]
    exact b

end Persist

end PlasmaLean.Circular.Construction.Flow
