/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCostBounds

/-! # Second-order vacuum cost from a first derivative of the reference data -/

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

theorem vacuum_cost_limit {D : Set Space} (cp : IsCompact D)
    (Φ : ℝ → Space ≃ₜ Space) (B : ℝ → Space → Space) (K e : ℝ → ℝ)
    (b : ℝ → ShellL2 D) (b₀ v₀ : ShellL2 D) (p₀ : ShellProjection D b₀ v₀)
    (lim : Tendsto b (𝓝[≠] 0) (𝓝 b₀)) (lk : Tendsto K (𝓝[≠] 0) (𝓝 1))
    (data : ∀ᶠ s in 𝓝[≠] (0:ℝ), ContDiff ℝ 2 (Φ s) ∧ ContDiff ℝ 2 (Φ s).symm ∧
      StretchBound (Φ s) D (K s) ∧ StretchBound (Φ s).symm (Φ s '' D) (K s) ∧
      MomentCost (Φ s '' D) (B s) (e s) ∧
      ⇑(b s) =ᵐ[volume.restrict D] s⁻¹ • pushField (Φ s).symm (B s)) :
    Tendsto (fun s => e s / s^2) (𝓝[≠] 0) (𝓝 (‖v₀‖^2)) := by
  choose v hv using fun s => projection_exists cp (b s)
  have lv := projected_limit cp b v b₀ v₀ (Eventually.of_forall hv) p₀ lim
  have bounds : ∀ᶠ s in 𝓝[≠] (0:ℝ),
      ‖v s‖^2 / K s ≤ e s / s^2 ∧ e s / s^2 ≤ K s * ‖v s‖^2 := by
    filter_upwards [data,self_mem_nhdsWithin,lk.eventually (lt_mem_nhds zero_lt_one)]
      with s hs ns pos
    obtain ⟨a,c,u,l,m,g⟩ := hs
    obtain ⟨lower,upper⟩ := cost_bounds cp a c u l m (show s ≠ 0 from ns) (hv s) g
    exact ⟨(div_le_iff₀ pos).mpr (by rw [mul_comm]; exact lower),upper⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [div_one,Pi.div_def] using lv.div lk one_ne_zero) (by simpa only [one_mul,Pi.mul_def] using lk.mul lv)
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)

end Persist

end PlasmaLean.Circular.Construction.Flow
