/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastDual

/-! # Quadratic entropy with the full angular dissipation retained -/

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

variable {L : ℝ≥0} {y : Total}

/-- Recover the exact negative term discarded in the entropy comparison. -/
theorem entropy_exact (Y : Law Species.μ) (δ : ℝ) (z : Total)
    (a : ∀ᵐ x ∂ν, |y x| ≤ L) :
    let b := Entropy.quadratic L
    let x := (entropy_square a).1.toLp _
    massFunctional (b.term y (z + Y.generator 1 δ y)) =
      massFunctional (b.term y z) - 2 * Y.loss δ x := by
  intro b x
  have e : ⇑x =ᵐ[ν] y := (entropy_square a).1.coeFn_toLp
  have d := compatible_generator Y δ 0 y x e.symm
  rw [Law.loss,mul_neg,sub_neg_eq_add,← sub_eq_iff_eq_add',← map_sub,mass_eq,
    L2.inner_def,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [a,e,d,b.term_ae y z,b.term_ae y (z + Y.generator 1 δ y),
    Lp.coeFn_add z (Y.generator 1 δ y),
    Lp.coeFn_sub (b.term y (z + Y.generator 1 δ y)) (b.term y z)] with u h f g c i j l
  have r : b.grad (y u) = 2*y u := by
    change 2*max (-L:ℝ) (min L (y u)) = _
    rw [min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]
  rw [l,Pi.sub_apply,i,c,r,j,Pi.add_apply,g,Real.inner_apply,f]
  ring

open Discrepancy.Comparison
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {ν₀ : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (ν₀ i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T} {f : ℝ → Total}

/-- Exact quadratic entropy derivative along a regularized pulse. -/
theorem entropy_deriv (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (bound : ∀ᵐ x ∂ν, |f t x| ≤ L) :
    let b := Entropy.quadratic L
    let x := (entropy_square bound).1.toLp _
    HasDerivAt (fun z => massFunctional (b.lift (f z)))
      (massFunctional (b.term (f t) (reaction a f t)) - 2 * (multi h δ).loss δ x) t := by
  intro b x
  have y := pull_path (Species.streaming m q pm (E k p u) (B k p D u))
    (Pulse.gain a h δ) r.evolution.equation ht
  rw [a.split] at y
  rw [← entropy_exact (multi h δ) δ (reaction a f t) bound]
  exact mass_deriv m q pm (E k p u) (B k p D u) (b.pulled m q pm (E k p u) (B k p D u) y)

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
