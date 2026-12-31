/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditSectionsR3Theorem

/-! # Realization of the analytic section lemma by a harmonic polynomial -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace SectionAudit
open Metric

/-- A single seed, independent of the small section scale, realizes the
hypotheses of the analytic sections theorem. Its twist is expressed in
the unit-minor-axis convention. -/
theorem realized :
    ∃ (p : Poly) (τ₀ : ℝ), τ₀ ≠ 0 ∧ IsHarmonic p ∧ Seed.Fits p ∧
      VacuumField domain (target p) ∧ Nonempty (Flow p (2*π)) ∧
      ∀ F : Flow p (2*π),
      ∃ (e : OpenPartialHomeomorph Plane Plane) (T : ℝ → Plane → Plane),
      0 ∈ e.source ∧ normal e 0 = 0 ∧ AnalyticAt ℝ (normal e) 0 ∧
      HasStrictFDerivAt (normal e) principal 0 ∧ Coefficient T τ₀ ∧
      ∃ s₀ > (0:ℝ), ∃ c > (0:ℝ), c = |τ₀|/(8*π^2) ∧
      ∀ s ∈ Ioo (0:ℝ) s₀, Annulus F e τ₀ s (T s) ∧
        ∃ (X : ℝ → Plane) (ϖ : ℝ),
          AnalyticOnNhd ℝ X univ ∧ (∀ t, (X t).2 ∈ Ioo 1 5) ∧
          (∀ t, X (t+2*π) = X t + (2*π,0)) ∧
          (∀ t, 0 < deriv (fun y => (X y).1) t) ∧
          (∀ t, T s (X t) = X (t+ϖ)) ∧
          |ϖ - 2*π*omega| ≤ 4 * |τ₀| * s^2 ∧
          (∀ j : ℕ, 0 < j → c*s^2/j ≤
            infDist ((j:ℝ)*ϖ/(2*π)) (range (Int.cast : ℤ → ℝ))) ∧
          AnalyticOnNhd ℝ (place e s ∘ X) univ ∧
          (∀ t, F.returnMap (place e s (X t)) = place e s (X (t+ϖ))) ∧
          Disk F (place e s ∘ X) := by
  obtain ⟨_,_,_,_,A,B,τ,a,b,ha,hb,hd,mag,P,k,_,build⟩ := magnetic_twist_construction
  have ht : τ ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) mag)
  obtain ⟨z,_,hh,hp,vac,_,flow,all⟩ := build 0
  exact ⟨P + Control.tail k z,τ/B^2,div_ne_zero ht (pow_ne_zero _ b.ne'),hh,hp,vac,flow,
    fun F => sections (all F) hh hp a b ha hb hd ht⟩

end SectionAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
