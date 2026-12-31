/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFlux

/-! # Source and entropy estimates independent of scattering -/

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

theorem entropy_cost {A : ℝ≥0} {x : Total} (a : ∀ᵐ z ∂ν, |x z| ≤ A) (y : Total) :
    massFunctional ((Entropy.quadratic A).term x y) ≤ 2 * A * ‖y‖ := by
  let b := Entropy.quadratic A
  rw [mass_eq,L1.norm_eq_integral_norm,← integral_const_mul]
  refine integral_mono_ae (L1.integrable_coeFn _) ((L1.integrable_coeFn y).norm.const_mul _) ?_
  filter_upwards [a,b.term_ae x y] with z h e
  have j : b.grad (x z) = 2*x z := by
    change 2*max (-A:ℝ) (min A (x z)) = _
    rw [min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]
  rw [e,j,Real.norm_eq_abs]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  gcongr

theorem mass_norm {x : Total} (a : ∀ᵐ z ∂ν, 0 ≤ x z) :
    massFunctional x = ‖x‖ := by
  rw [mass_eq,L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [a] with z h
  exact (Real.norm_of_nonneg h).symm

theorem mass_le (x : Total) : massFunctional x ≤ ‖x‖ := by
  rw [mass_eq,L1.norm_eq_integral_norm]
  exact integral_mono (L1.integrable_coeFn _) (L1.integrable_coeFn _).norm
    (fun _ => le_abs_self _)

open Discrepancy.Comparison
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {ν₀ : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (ν₀ i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T} {f : ℝ → Total}

theorem reaction_norm (a : Source q T ρ M N P G) (f : ℝ → Total) (t : ℝ) :
    ‖reaction a f t‖ ≤ (a.K + |ρ|) * ‖f t‖ := by
  have l : LipschitzWith a.K (a.spatial t) :=
    RelFiber.lift_lip ENNReal.one_ne_top a.joint a.lip a.zero _
  have z : a.spatial t 0 = 0 := by simp [Source.spatial,RelFiber.lift]
  have b := l.norm_sub_le (f t) 0
  rw [z,sub_zero,sub_zero] at b
  rw [add_mul]
  refine (norm_sub_le _ _).trans (add_le_add b ?_)
  rw [norm_smul,Real.norm_eq_abs]

theorem count_deriv (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => massFunctional (f s)) (massFunctional (reaction a f t)) t := by
  have y := pull_path (Species.streaming m q pm (E k p u) (B k p D u))
    (Pulse.gain a h δ) r.evolution.equation ht
  rw [a.split] at y
  have j := mass_deriv m q pm (E k p u) (B k p D u) y
  rw [map_add,mass_generator,add_zero] at j
  exact j

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
