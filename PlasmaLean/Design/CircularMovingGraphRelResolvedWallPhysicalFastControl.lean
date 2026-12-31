/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastAbsorbed

/-! # Relative entropy inequality with an arbitrarily small angular residual -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

open MaxwellGroup Discrepancy.Comparison
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {ν₀ : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (ν₀ i)}
    {pm : ∀ i, 0 < m i} {κ : MaxwellGroup.Kernel} {p : 0 ≤ T} {D H : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T} {f : ℝ → Total}
    {φ χ : Weight}
variable {L K η t : ℝ}

theorem scalar_split {a b c d η K : ℝ}
    (u : a ≤ 2 * b * (K * b + η) + c) (v : c ≤ 2 * d + η^2) :
    a - 2 * d ≤ (2*K+1) * b^2 + 2 * η^2 := by
  nlinarith only [u,v,sq_nonneg (b-η)]

theorem control (r : Pulse a h m pm κ p D δ R x₀ u₀ u f)
    (g : RadialTrial χ) (k : Cost G q T ρ M N P L K)
    (ht : t ∈ Ioo 0 T)
    (s : Truncated L (f t)) (j : Truncated L (g.test.density t))
    (err : Bound (collision a t (g.test.density t) - timeSlope χ t) η)
    (w : Cheap h δ η (drag χ m q (E κ p u) (B κ p D u) t)) :
    ∃ v, HasDerivAt (fun s => size (discrepancy f χ s)^2) v t ∧
      v ≤ (2*K+1) * size (discrepancy f χ t)^2 + 2 * η^2 := by
  obtain ⟨A,b⟩ := Angular.cap r g.test
  have c := b t (Ioo_subset_Icc_self ht)
  have v := variation_exact r g.smooth g.compact ht c
  have x := Sample.initial_square (r.evolution.box t (Ioo_subset_Icc_self ht))
  have y : MemLp (⇑(g.test.density t)) 2 ν := by
    refine (x.sub (entropy_square c).1).ae_eq ?_
    filter_upwards [Lp.coeFn_sub (f t) (g.test.density t)] with z hz
    rw [Pi.sub_apply,hz,Pi.sub_apply,sub_sub_cancel]
  obtain ⟨_,m,o⟩ := w
  have n := radial_defect g a h pm (E κ p u) (B κ p D u) δ t f k x s y j err
  refine ⟨_,v.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [size,← eLpNorm_congr_ae (discrepancy_ae f g.test s)]
    exact (entropy_square (b s (Ioo_subset_Icc_self hs))).2.symm
  have y₀ : size (discrepancy f χ t) = size (⇑(f t - g.test.density t)) :=
    congrArg ENNReal.toReal (eLpNorm_congr_ae (discrepancy_ae f g.test t).symm)
  rw [y₀]
  exact scalar_split (dual_split c m n) (o _)

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
