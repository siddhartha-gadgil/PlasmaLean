/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemoveLocal

/-! # Compact lifted tests in the paired weak inequalities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Remove

variable {m g j ψ : Domain → ℝ} {N U : ℝ}

theorem unweighted_data {T D : ℝ} {K : Set Space} {V : Domain → Point}
    (ν : ℝ → ℝ) (o : Outer ψ) (k : IsCompact K)
    (v : Measurable V) (n : ∀ᵐ z ∂region T K, ‖((1:ℝ),V z)‖ ≤ D)
    (i : Integrable m (region T K)) (c : ∀ᵐ z ∂region T K, |m z| ≤ U)
    (src : Integrable g (region T K))
    (ij : Integrable j (region T K)) (cj : ∀ᵐ z ∂region T K, |j z| ≤ N) :
    Data T K V (diffusive ν) m g j ψ := by
  obtain ⟨_,_,y⟩ := o.bounds
  have e := o.smooth.continuous.aestronglyMeasurable (μ := region T K)
  have h := ae_of_all (region T K) fun z => (y z).1
  refine Data.bounded k (diffusive_commutes ν) (ae_of_all _ o.diff)
    v.snd.aestronglyMeasurable i.aestronglyMeasurable ij.aestronglyMeasurable e
    (D := D) ?_ c cj h
    (stage_integrable (o.base_action i v n ν) src e h (o.base_grad ij))
  filter_upwards [n] with z t
  exact (norm_snd_le (V z)).trans ((norm_snd_le ((1:ℝ),V z)).trans t)

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {i : Fin 6} {α R ε h b : ℝ} {K : Set Space} (s : Setup r i α R)

theorem planar_speed (K : Set Space) :
    ∀ᵐ z ∂region T K, ‖((1:ℝ),planar r i z)‖ ≤ max 1 s.B := by
  filter_upwards [ae_time T K] with z t
  have u : ‖(planar r i z).1‖ ≤ 1 := Average.V_bound (masses_pos i) z.2.2
  rw [Prod.norm_def]
  change max ‖(1:ℝ)‖ ‖planar r i z‖ ≤ _
  rw [norm_one,Prod.norm_def]
  exact max_le (le_max_left _ _) (max_le_max u (planar_bound s z t))

/-- This supplies the weighted input of the compact weak inequality
for all fixed smoothing parameters. No angular or derivative integral
appears in the hypotheses. -/
theorem localized_data (o : Outer ψ)
    (a : 0 < ε) (b : ε ≤ 1) (p : 0 < h) (q : h ≤ ε)
    (k : IsCompact K) (f : AEStronglyMeasurable m (region T K))
    (c : ∀ᵐ z ∂region T K, |m z| ≤ U) (v : Inside T K R m)
    (src : Integrable g (region T K))
    (mj : AEStronglyMeasurable j (region T K))
    (cj : ∀ᵐ z ∂region T K, |j z| ≤ N)
    (vj : ∀ᵐ z ∂region T K, R ≤ ‖z.2.2‖ → j z = 0) :
    Data T K (planar r i) (diffusive (angle i)) m g j (weighted s ε h ψ) := by
  have im : Integrable m (region T K) := by
    apply compact_momentum (R := R) k f c
    filter_upwards [v] with z y u
    exact by_contra fun w => (y w).2.not_ge u
  have ij := compact_momentum k mj cj vj
  have cut := lift_bound s a p.le (q.trans b)
  have dz : ∀ᵐ z ∂region T K, DifferentiableAt ℝ (lift s ε h) z :=
    (ae_momentum T K).mono fun z y => (lift_smooth s ε p z y).differentiableAt (by simp)
  have ia := o.local_action im (planar_measurable r i) (planar_speed s K)
    (ae_smooth T K (lift_smooth s ε p)) cut dz (action_mass s a b p q im v)
  have ig := o.local_grad ij cut dz (weighted_error s a b p (q.trans b) k mj cj vj)
  obtain ⟨_,_,y⟩ := o.bounds
  have d := weighted_smooth s o.smooth ε p
  have x := ae_smooth T K d
  have x' := ae_of_all (region T K) (weighted_bound s (fun z => (y z).1) a p.le (q.trans b))
  have t : ∀ᵐ z ∂region T K, ‖(planar r i z).2‖ ≤ s.B :=
    (ae_time T K).mono fun z u => planar_bound s z u
  refine Data.bounded k (diffusive_commutes _) ?_
    (planar_measurable r i).snd.aestronglyMeasurable f mj x t c cj x'
    (stage_integrable ia src x x' ig)
  exact (ae_momentum T K).mono fun z u => (d z u).differentiableAt (by simp)

end Wedge.Remove
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
