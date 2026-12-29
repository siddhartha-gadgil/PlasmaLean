/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularResidual
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyTest

/-! # Integrating the pulled-back relative entropy on the whole phase space -/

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


def massFunctional : Total →L[ℝ] ℝ := L1.integralCLM

theorem mass_eq (y : Total) : massFunctional y = ∫ z, y z ∂ν :=
  (L1.integral_eq y).symm.trans (L1.integral_eq_integral y)

theorem mass_preserved {Y : Phase → Phase} (c : MeasurePreserving Y ν ν)
    {x y : Total} (a : ⇑x =ᵐ[ν] y ∘ Y) : massFunctional x = massFunctional y := by
  rw [mass_eq,mass_eq,integral_congr_ae a]
  exact (integral_map c.measurable.aemeasurable (Lp.stronglyMeasurable y).aestronglyMeasurable).symm.trans
    (by rw [c.map_eq])

theorem mass_transport (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (D H : Flight.Field)
    (s t : ℝ) (y : Total) : massFunctional (transport m q pm D H 1 s t y) = massFunctional y :=
  mass_preserved (Species.preserves m q pm D H t s) (transport_ae m q pm D H 1 s t y)

theorem mass_generator (Y : Law Species.μ) (δ : ℝ) (y : Total) :
    massFunctional (Y.generator 1 δ y) = 0 := by
  have j : massFunctional (Y.mix 1 y) = massFunctional y := by
    rw [Y.mix_apply,map_sum]
    simp only [map_smul,smul_eq_mul]
    have u (j : Turn) : massFunctional (Y.pull 1 j y) = massFunctional y :=
      mass_preserved (Y.mp j) (Y.pull_ae 1 j y)
    simp [u,Turn,Fintype.card_prod]
  simp [Law.generator,j]

theorem mass_dissipates (b : Entropy) (h : ∀ i, Measurable (ν₀ i))
    (pd : 0 < δ) (y z : Total) :
    massFunctional (b.term y (z + (multi h δ).generator 1 δ y)) ≤
    massFunctional (b.term y z) := by
  have d := mass_generator (multi h δ) δ (b.lift y)
  rw [← add_zero (massFunctional (b.term y z)),← d,← map_add,mass_eq,mass_eq]
  refine integral_mono_ae (L1.integrable_coeFn _) (L1.integrable_coeFn _) ?_
  filter_upwards [b.jensen h pd y,b.term_ae y z,b.term_ae y (z+(multi h δ).generator 1 δ y),
    Lp.coeFn_add z ((multi h δ).generator 1 δ y),
    Lp.coeFn_add (b.term y z) ((multi h δ).generator 1 δ (b.lift y))] with u l a e f k
  rw [e,f,k,Pi.add_apply,mul_add,Pi.add_apply,a]
  exact add_le_add le_rfl l

theorem mass_deriv (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (D H : Flight.Field)
    {y : ℝ → Total} {v : Total} {t : ℝ}
    (d : HasDerivAt (fun s => transport m q pm D H 1 s 0 (y s))
      (transport m q pm D H 1 t 0 v) t) :
    HasDerivAt (fun s => massFunctional (y s)) (massFunctional v) t := by
  have u := massFunctional.hasFDerivAt.comp_hasDerivAt t d
  simpa only [Function.comp_def,mass_transport] using u

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
