/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallVacuumCostLimit

/-! # Quadratic limit for the true minimum without differentiating the minimizing field -/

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

theorem minimum_bulk_limit {D U : Set Space} (cp : IsCompact D)
    {Y : Space → Space} (vac : VacuumField U Y) (sub : D ⊆ U)
    (Φ : ℝ → Space ≃ₜ Space) (K : ℝ → ℝ)
    (v : ∀ s : ℝ, ShellL2 (Φ s '' D))
    (b : ℝ → ShellL2 D) (b₀ v₀ : ShellL2 D) (p₀ : ShellProjection D b₀ v₀)
    (lim : Tendsto b (𝓝[≠] 0) (𝓝 b₀)) (lk : Tendsto K (𝓝[≠] 0) (𝓝 1))
    (data : ∀ᶠ s in 𝓝[≠] (0:ℝ), ContDiff ℝ 2 (Φ s) ∧ ContDiff ℝ 2 (Φ s).symm ∧
      StretchBound (Φ s) D (K s) ∧ StretchBound (Φ s).symm (Φ s '' D) (K s) ∧
      Φ s '' D ⊆ U ∧ LeastShell (Φ s '' D) (pushField (Φ s) Y) (v s) ∧
      ⇑(b s) =ᵐ[volume.restrict D] s⁻¹ • (Y - pushField (Φ s).symm Y)) :
    Tendsto (fun s => (∫ y in Φ s '' D, ‖v s y - Y y‖^2) / s^2)
      (𝓝[≠] 0) (𝓝 (‖v₀‖^2)) := by
  apply vacuum_cost_limit cp Φ (fun s => pushField (Φ s) Y - Y) K
    (fun s => ∫ y in Φ s '' D, ‖v s y - Y y‖^2) b b₀ v₀ p₀ lim lk
  filter_upwards [data] with s hs
  obtain ⟨reg,inv,up,lo,inc,m,eq⟩ := hs
  have a : ContDiff ℝ 1 (Φ s) := reg.of_le (by norm_num)
  have c : ContDiff ℝ 1 (Φ s).symm := inv.of_le (by norm_num)
  have cb := push_cont a (fun x _ => homeo_nz (Φ s) a c x)
    (vac.contDiffOn.continuousOn.mono sub)
  refine ⟨reg,inv,up,lo,m.relative_cost (cp.image (Φ s).continuous) cb
    ⟨U,vac.isOpen,inc,vac.contDiffOn.of_le (by norm_num),vac.curl_eq_zero⟩,?_⟩
  have e : pushField (Φ s).symm (pushField (Φ s) Y - Y) = Y - pushField (Φ s).symm Y := by
    have h := push_inverse (Φ s) a c Y
    funext x
    conv => rhs; rw [Pi.sub_apply,← congrFun h x]
    simp only [pushField,Pi.sub_apply,map_sub,smul_sub]
  rw [e]
  exact eq

end Persist

end PlasmaLean.Circular.Construction.Flow
