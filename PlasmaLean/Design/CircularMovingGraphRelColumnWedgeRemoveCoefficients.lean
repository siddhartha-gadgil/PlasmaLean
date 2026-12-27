/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemoveRecover

/-! # Physical coefficients for both compact comparison inequalities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Remove

structure Coefficients (T : ℝ) (K : Set Space) (R : ℝ)
    (m g j : Domain → ℝ) : Prop where
  discrepancy : AEStronglyMeasurable m (region T K)
  bounded : ∃ C : ℝ, ∀ᵐ z ∂region T K, |m z| ≤ C
  inside : Inside T K R m
  source : Integrable g (region T K)
  error : AEStronglyMeasurable j (region T K)
  limited : ∃ N : ℝ, ∀ᵐ z ∂region T K, |j z| ≤ N
  vanish : ∀ᵐ z ∂region T K, R ≤ ‖z.2.2‖ → g z = 0 ∧ j z = 0

namespace Coefficients

variable {ψ : ℝ × Space → ℝ} {ψ' m g j : Domain → ℝ} {B : ℝ}
variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {i : Fin 6} {α R ε h b U : ℝ} {K : Set Space} (s : Setup r i α R)
variable (w : Coefficients T K R m g j)
include w

theorem zero (a : R ≤ B) :
    ∀ᵐ z ∂region T K, B ≤ ‖z.2.2‖ → m z = 0 ∧ g z = 0 ∧ j z = 0 := by
  filter_upwards [w.inside,w.vanish] with z q u v
  exact ⟨by_contra fun x => (q x).2.not_ge (a.trans v),u (a.trans v)⟩

theorem weighted_data (o : Outer ψ') (a : 0 < ε) (b : ε ≤ 1) (p : 0 < h) (q : h ≤ ε)
    (k : IsCompact K) :
    Data T K (planar r i) (diffusive (angle i)) m g j (weighted s ε h ψ') := by
  obtain ⟨C,c⟩ := w.bounded
  obtain ⟨N,n⟩ := w.limited
  exact localized_data s o a b p q k w.discrepancy c w.inside w.source
    w.error n (w.vanish.mono fun _ v y => (v y).2)

include s in
theorem base_data (o : Outer ψ') (k : IsCompact K) :
    Data T K (planar r i) (diffusive (angle i)) m g j ψ' := by
  obtain ⟨C,c⟩ := w.bounded
  obtain ⟨N,n⟩ := w.limited
  have u := w.zero le_rfl
  have mi := compact_momentum k w.discrepancy c (u.mono fun _ v y => (v y).1)
  have ji := compact_momentum k w.error n (u.mono fun _ v y => (v y).2.2)
  exact unweighted_data (angle i) o k (planar_measurable r i) (planar_speed s K) mi c w.source ji n

theorem weighted_limit (l : 0 < B) (v : R ≤ B) (c : ContDiff ℝ ∞ ψ) (u : HasCompactSupport ψ)
    (a : 0 < ε) (b : ε ≤ 1) (p : 0 < h) (q : h ≤ ε) (k : IsCompact K) :
    Integrable (reduced (planar r i) (angle i) m g j ψ (lift s ε h)) (region T K) ∧
    Tendsto (fun ρ => iterated T K (stage (planar r i) (diffusive (angle i)) m g j
      (mask ρ (weighted s ε h (outer B ψ))))) (𝓝[>] 0)
        (𝓝 (iterated T K (reduced (planar r i) (angle i) m g j ψ (lift s ε h)))) := by
  apply recover l c u _ (w.zero v) (w.weighted_data s (outer_test l c u) a b p q k)
  exact (ae_momentum T K).mono fun z y => (lift_smooth s ε p z y).differentiableAt (by simp)

end Coefficients

end Wedge.Remove
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
