/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.MirrorTail

/-! # Data for comparing two one-pass actions at order j -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Clipped
open Set MeasureTheory Real Filter
open scoped Topology

/-- L and N are the length densities. G and H are the signed gaps.
Only the reference gap requires uniform control of its angular derivative. -/
structure Profiles (θ : ℝ) (j : ℕ) (L N G H : ℝ → ℝ → ℝ)
    (dL dG : ℝ → ℝ) (M K : ℝ) : Prop where
  ht : θ ∈ Ioo 0 π
  hj : 0 < j
  hm : 0 ≤ M
  hk : 0 ≤ K
  reg : ∀ᶠ e in 𝓝[≠] (0:ℝ), ContinuousOn (L e) (Icc (-π) π) ∧
    ContinuousOn (N e) (Icc (-π) π) ∧ ContinuousOn (G e) (Icc (-π) π) ∧
    ContinuousOn (H e) (Icc (-π) π) ∧ ∀ t ∈ Icc (-π) π,
      |L e t| ≤ M ∧ √(H e t) ≤ M ∧ |N e t-L e t| ≤ K*|e^j| ∧ |H e t-G e t| ≤ K*|e^j|
  near : ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝 (0:ℝ), ∀ t ∈ Icc (-π) π,
    |G e t - (cos t - cos θ)| < δ ∧ ∃ d, HasDerivAt (G e) d t ∧ |d + sin t| < δ
  limits : ∀ t ∈ Ioo (-θ) θ,
    Tendsto (fun e => L e t) (𝓝[≠] 0) (𝓝 1) ∧
    Tendsto (fun e => (N e t - L e t) / e^j) (𝓝[≠] 0) (𝓝 (dL t)) ∧
    Tendsto (fun e => (H e t - G e t) / e^j) (𝓝[≠] 0) (𝓝 (dG t))

end PlasmaLean.Circular.Clipped
