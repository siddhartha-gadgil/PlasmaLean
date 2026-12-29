/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularBarrier
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorLift

/-! # L² estimates integrated over the momentum fibers -/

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

open Discrepancy.Exterior
variable {L : ℝ} {x y : Total}


def Truncated (L : ℝ) (x : Total) :=
  ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → x z = 0

theorem fibers (m : MemLp (⇑x) 2 ν) (h : Truncated L x) :
    ∀ᵐ z, MemLp (⇑(atPoint x z)) 2 Species.μ ∧ confined L (atPoint x z) := by
  filter_upwards [m.integrable_sq.prod_right_ae,RelFiber.curry_ae ENNReal.one_ne_top x,
    Measure.ae_ae_of_ae_prod h] with z a b c
  constructor
  · refine (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable _)).mpr ?_
    exact a.congr (b.mono fun _ e => (congrArg (· ^ 2) e).symm)
  · exact (b.and c).mono fun _ e k => e.1.trans (e.2 k)

theorem fibers_bound {F U : Phase → ℝ} {k : ℝ} (p : 0 ≤ k)
    (h : MemLp F 2 ν) (m : AEStronglyMeasurable U ν)
    (a : ∀ᵐ x,
      Integrable (fun y => U (x,y)^2) Species.μ ∧
      (∫ y, U (x,y)^2 ∂Species.μ) ≤ k^2 * ∫ y, F (x,y)^2 ∂Species.μ) :
    Bound U (k*size F) := by
  have j := h.integrable_sq
  have b := j.integral_prod_left.const_mul (k^2)
  have i : Integrable (fun z => U z ^ 2) ν := by
    refine (integrable_prod_iff (m.pow 2)).mpr ⟨a.mono fun _ u => u.1,?_⟩
    simp only [Pi.pow_apply,Real.norm_eq_abs,abs_pow,sq_abs]
    refine b.mono' ((m.pow 2).integral_prod_right') ?_
    filter_upwards [a] with z e
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact e.2
  refine Bound.of_square ((memLp_two_iff_integrable_sq m).mpr i)
    (mul_nonneg p (size_nonneg _)) ?_
  rw [mul_pow,size,square_integral h,integral_prod _ j,← integral_const_mul,integral_prod _ i]
  exact integral_mono_ae i.integral_prod_left b (a.mono fun _ e => e.2)

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
