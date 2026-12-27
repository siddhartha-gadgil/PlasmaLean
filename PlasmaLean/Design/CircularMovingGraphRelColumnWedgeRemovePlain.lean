/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemoveCoefficients

/-! # Unweighted comparison for arbitrary angular rates including ballistic species -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Remove

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {i : Fin 6} {α R ε h B : ℝ} {K : Set Space}
    {ψ : ℝ × Space → ℝ}

theorem common_speed (r : Realization T e M P D Z L d par angle H l r₀) (i : Fin 6)
    (K : Set Space) :
    ∃ A : ℝ, ∀ᵐ z ∂region T K, ‖((1:ℝ),planar r i z)‖ ≤ A := by
  refine ⟨max 1 (2*(‖charges e i‖*(D + drivenEnvelope e M P D T par))),?_⟩
  filter_upwards [ae_time T K] with z t
  have u : ‖(planar r i z).1‖ ≤ 1 := Average.V_bound (masses_pos i) z.2.2
  rw [Prod.norm_def]
  change max ‖(1:ℝ)‖ ‖planar r i z‖ ≤ _
  rw [norm_one,Prod.norm_def]
  exact max_le (le_max_left _ _) (max_le_max u
    (true_bound r i (x := (z.1,z.2.1 2)) t z.2.2))

theorem Coefficients.any_data {m g j ψ : Domain → ℝ} (w : Coefficients T K R m g j)
    (r : Realization T e M P D Z L d par angle H l r₀) (i : Fin 6)
    (o : Outer ψ) (k : IsCompact K) :
    Data T K (planar r i) (diffusive (angle i)) m g j ψ := by
  obtain ⟨_,c⟩ := w.bounded
  obtain ⟨_,n⟩ := w.limited
  obtain ⟨_,p⟩ := common_speed r i K
  have u := w.zero le_rfl
  have mi := compact_momentum k w.discrepancy c (u.mono fun _ v y => (v y).1)
  have ji := compact_momentum k w.error n (u.mono fun _ v y => (v y).2.2)
  exact unweighted_data (angle i) o k (planar_measurable r i) p mi c w.source ji n

def plain (V : Domain → Point) (m g : Domain → ℝ) (ψ : ℝ × Space → ℝ) (z : Domain) :=
  m z * fderiv ℝ ψ (location z) (1,(V z).1) + g z * ψ (location z)

theorem Coefficients.plain_limit {m g j : Domain → ℝ}
    (r : Realization T e M P D Z L d par angle H l r₀) (i : Fin 6)
    (w : Coefficients T K R m g j)
    (v : 0 < B) (b : R ≤ B) (c : ContDiff ℝ ∞ ψ) (u : HasCompactSupport ψ)
    (k : IsCompact K) :
    Integrable (plain (planar r i) m g ψ) (region T K) ∧
    Tendsto (fun ρ => iterated T K (stage (planar r i) (diffusive (angle i)) m g j
      (mask ρ (outer B ψ)))) (𝓝[>] 0)
        (𝓝 (iterated T K (plain (planar r i) m g ψ))) := by
  have a := w.any_data r i (outer_test v c u) k
  have e : stage (planar r i) (diffusive (angle i)) m g j (outer B ψ) =ᵐ[region T K]
      plain (planar r i) m g ψ := by
    filter_upwards [w.zero b] with z y
    rcases lt_or_ge ‖z.2.2‖ B with o|o
    · exact stage_unweighted _ _ m g j v c u o
    · obtain ⟨a,d,h⟩ := y o
      simp [stage,plain,a,d,h]
  have i' := a.integrable.congr e
  refine ⟨i',?_⟩
  rw [iterated_eq i',← integral_congr_ae e,← iterated_eq a.integrable]
  exact a.iterated_limit

end Wedge.Remove
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
