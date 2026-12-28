/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakPay

/-! # Local radial support through reactions and angular scattering -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace PathCap

variable {v : ℝ≥0} {T t s P W L : ℝ} {D H : Flight.Field}
    {γ : ℝ → Space} {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {ρ δ M N : ℝ} {G : ℝ → Cell → Cell} {rate : Fin 6 → ℝ → ℝ}
    {x₀ : Total} {f : ℝ → Total}


def Supported (R : Space → ℝ) (u : Total) :=
  ∀ᵐ y ∂Species.ν, y.2.2 ∉ closedBall 0 (R y.1) → u y = 0

theorem supported_gain (a : Source q T ρ M N P G) (h : ∀ i, Measurable (rate i))
    {R : Space → ℝ} (b : Measurable R) (c : ∀ x, P ≤ R x)
    (ht : t ∈ Icc 0 T) (u : Total) (e : Supported R u) :
    Supported R (a.gain h δ t u) := by
  have l : Supported R (a.spatial t u) := by
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
    · simp only [imp_iff_not_or,not_not,mem_closedBall,dist_zero_right]
      exact (measurableSet_le measurable_snd.snd.norm (b.comp measurable_fst)).union
        (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable measurable_const)
    filter_upwards [Measure.ae_ae_of_ae_prod e,RelFiber.curry_ae ENNReal.one_ne_top u,
      RelFiber.lift_ae ENNReal.one_ne_top a.joint a.lip a.zero t u] with x j b f
    have d : ∀ᵐ y ∂Species.μ, y.2 ∉ closedBall 0 (R x) →
        RelFiber.curry ENNReal.one_ne_top u x y = 0 := by
      filter_upwards [j,b] with y i p m
      exact p.trans (i m)
    filter_upwards [a.reach t ht _ (c x) _ d,f] with y i m h
    exact m.symm.trans (i h)
  apply rotate_off _ l
  exact (multi h δ).mix_preserves 1 (S:={y : Phase | y.2.2 ∈ closedBall 0 (R y.1)})
    e (fun k y j => by
      change ((multi h δ).phase k y).2.2 ∈ closedBall (0:Space) (R y.1) at j
      rwa [mem_closedBall_zero_iff,multi_norm,← mem_closedBall_zero_iff] at j)

end PathCap
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
