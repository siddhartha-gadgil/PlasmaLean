/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedDilateInput

/-! # Realizing the reference inputs as physical matched launches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Edge
namespace Mollifier
variable {r R L a b M : ℝ}
open Flight.Species Kernel
variable {z₀ : Preparation} {c N : ℝ} (z : Zone z₀ c N) {q : ℝ}

/-- All constants are chosen before the input at a particular device
size. `Valid` lives entirely in the reference domain at radius `w/L`.
The support, seed, neutrality, Maxwell observation, stress and sup norm
statements are all taken in physical coordinates. The equation identifying
the surface integral with the curl and the equation for the divergence of
the corrected stress are separate from this preparation. -/
theorem realize (hq : 0 < q) (i : 0 < a) (j : 0 < b) (t : 0 < R) (M : ℝ) :
    ∃ w₀ Rₘ C K D : ℝ, 0 < w₀ ∧ 0 < Rₘ ∧ 0 < C ∧ 0 < K ∧ 0 < D ∧
      ∀ w : ℝ, w₀ ≤ w → ∀ᶠ L : ℝ in atTop, ∀ u : Input, Valid (w/L) R 1 a b M u →
        let physical := u.dilate L
        let state := physical.sources w a b
        Nonempty (SpatialLaunch z q Rₘ C K (thickening w physical.O) state.data) ∧
        ((∀ᵐ y ∂u.μ, y ∈ frontier u.I ∪ frontier u.O) →
        ∀ x d, Bulk physical w a b x d →
          (∀ y, |launch z q state.data (x,y) - distribution z d y| ≤ D*(w/L)) ∧
          (physical.S x = 0 → ∀ y, launch z q state.data (x,y) = distribution z d y)) := by
  obtain ⟨η,Rₘ,C,_,_,p,c,h⟩ := matched_device z hq
  obtain ⟨u₀,D,d,f⟩ := h _ _ (minimum_pos i j) (maximum_pos a b M)
  refine ⟨_,Rₘ,C,_,D,u₀,p,c,mul_pos (maximum_pos a b M) ceiling_pos,d,?_⟩
  intro w e
  obtain ⟨g,v⟩ := f w e
  have pw := u₀.trans_le e
  filter_upwards [eventually_ge_atTop (maximum a b M*w/η),
    eventually_gt_atTop (w/R)] with L m k
  intro u h
  have pl := g.trans_le m
  have b₀ := h.dilate pl
  obtain ⟨s,n⟩ := v L m _ _ (b₀.layers pw ((div_lt_iff₀ t).mp k) pl i j)
  exact ⟨s,fun e _ _ l => bulk_agreement b₀ pw (placements pl e) n l⟩

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
