/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularVariation

/-! # Full phase L² distance and differential inequality along an actual pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

open Discrepancy.Comparison
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {ν₀ : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (ν₀ i)}
    {pm : ∀ i, 0 < m i} {κ : MaxwellGroup.Kernel} {p : 0 ≤ T} {D H : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T} {f : ℝ → Total}
    {φ χ : Weight}


theorem distance_variation (r : Pulse a h m pm κ p D δ R x₀ u₀ u f)
    (pd : 0 < δ)
    (c : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i)) :
    (∀ t ∈ Icc 0 T, MemLp (discrepancy f χ t) 2 ν) ∧
    ContinuousOn (fun t => size (discrepancy f χ t)) (Icc 0 T) ∧
    ∀ t ∈ Ioo 0 T, ∀ C : ℝ, Bound (defect a ν₀ m (E κ p u) (B κ p D u) δ f χ t) C →
      ∃ v, HasDerivAt (fun s => size (discrepancy f χ s)^2) v t ∧
        v ≤ 2 * size (discrepancy f χ t) * C := by
  let d : Test χ := ⟨fun i => (c i).continuous,s⟩
  obtain ⟨A,b⟩ := cap r d
  let F := fun t => massFunctional ((Entropy.quadratic A).lift (f t - d.density t))
  have g : Continuous F := massFunctional.continuous.comp
    (((Entropy.quadratic A).lip.continuous_compLp (Entropy.zero _)).comp
      (r.evolution.equation.cont.sub d.density_cont))
  have a₀ (t : ℝ) (ht : t ∈ Icc 0 T) :
      F t = size (discrepancy f χ t) ^ 2 := by
    rw [size,← eLpNorm_congr_ae (discrepancy_ae f d t)]
    exact (entropy_square (b t ht)).2
  refine ⟨fun t ht => (entropy_square (b t ht)).1.ae_eq (discrepancy_ae f d t),?_,?_⟩

  · apply g.sqrt.continuousOn.congr
    intro t ht
    dsimp only
    rw [a₀ t ht,Real.sqrt_sq (size_nonneg _)]
  intro t ht C u₁
  obtain ⟨v,dv,hv⟩ := entropy_variation r (Entropy.quadratic A) pd c s ht
  refine ⟨v,dv.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with t ht
    exact (a₀ t (Ioo_subset_Icc_self ht)).symm
  · rw [size,← eLpNorm_congr_ae (discrepancy_ae f d t)]
    exact hv.trans (entropy_source (b t (Ioo_subset_Icc_self ht))
      (u₁.congr (defect_ae a h m pm (E κ p u) (B κ p D u) δ f c s t).symm))

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
