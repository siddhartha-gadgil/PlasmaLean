/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWireContinuity
public import PlasmaLean.Design.CircularWireClearance
public import PlasmaLean.Design.CircularWireExterior
public import PlasmaLean.Design.CircularWireVolume

/-! # Exact replacement of disjoint filaments by smooth volume currents -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

open Metric
variable {N : ℕ} {K : Set Space} {γ : Fin N → ℝ → Space}

structure Wires (K : Set Space) (μ : ℝ) (γ : Fin N → ℝ → Space) (b : Fin N → ℝ)
    (r : ℝ) (f : ℝ → ℝ) : Prop where
  positive : 0 < r
  smooth : ContDiff ℝ ∞ f
  outside : ∀ s, r^2 ≤ s → f s = (Real.sqrt s ^ 3)⁻¹
  nonnegative : ∀ s, 0 ≤ s → 0 ≤ wireWeight f s
  mass : (∫ x : Space, wireWeight f (‖x‖^2) / (4*π)) = 1
  clear : ∀ i, Disjoint (cthickening r (range (γ i))) K
  separate : Pairwise (fun i j => Disjoint (cthickening r (range (γ i)))
    (cthickening r (range (γ j))))
  field : ∀ i, ContDiff ℝ ∞ (wireField f μ (b i) (γ i))
  current : ∀ i, ContDiff ℝ ∞ (wireCurrent f (b i) (γ i))
  conserve : ∀ i x, divergence (fderiv ℝ (wireCurrent f (b i) (γ i)) x) = 0
  maxwell : ∀ i x, divergence (fderiv ℝ (wireField f μ (b i) (γ i)) x) = 0 ∧
    curl (fderiv ℝ (wireField f μ (b i) (γ i)) x) = μ • wireCurrent f (b i) (γ i) x
  exterior : ∀ i x, x ∉ cthickening r (range (γ i)) →
    wireField f μ (b i) (γ i) x = filamentField μ (b i) (γ i) 0 (2*π) x ∧
    wireCurrent f (b i) (γ i) x = 0
  jets : ∀ n, jet K n (fun x => ∑ i, wireField f μ (b i) (γ i) x) =
    jet K n (fun x => ∑ i, filamentField μ (b i) (γ i) 0 (2*π) x)

theorem smooth_wires [CompactSpace ↥K] (ok : ∀ i, LoopOK K (γ i))
    (sep : Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))))
    (μ : ℝ) (b : Fin N → ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ f, Wires K μ γ b r f := by
  filter_upwards [self_mem_nhdsWithin, wire_clearance ok sep] with r hr hc
  obtain ⟨f,cf,out,pos⟩ := wire_profile (show 0 < r from hr)
  exact ⟨f,hr,cf,out,pos,wire_volume hr cf out,hc.1,hc.2,
    fun i => wireField_smooth cf (ok i) μ (b i),
    fun i => wireCurrent_smooth cf (ok i) (b i),
    fun i => wire_conservation cf (ok i) (b i),
    fun i => wire_maxwell cf (ok i) μ (b i),
    fun i _ hx => wire_exterior hr cf out hx μ (b i),
    wire_jet ok hr cf out hc.1 μ b⟩

end PlasmaLean.Circular.CoilControl
