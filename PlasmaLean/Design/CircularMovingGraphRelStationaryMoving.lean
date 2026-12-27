/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelStationarySystem

/-! # Continuity under moving momentum tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

variable {F : ℝ → Space → ℝ} {ρ : ℝ → Measure Space}

/-- Weak continuity against every jointly continuous time-momentum test. -/
def Moving (P : (Space → ℝ) → ℝ → ℝ) : Prop :=
  ∀ F : ℝ → Space → ℝ, Continuous (Function.uncurry F) →
    ContinuousOn (fun t => P (F t) t) (Icc (0:ℝ) 10)

/-- Restricting a joint test to one time. -/
theorem test_slice (c : Continuous (Function.uncurry F)) (t : ℝ) :
    Continuous (F t) :=
  c.comp (continuous_const.prodMk continuous_id)

/-- Weak continuity on fixed tests extends to moving tests under a uniform
bound on the functional in the supremum norm of the momentum ball. -/
theorem moving_of_bound {P : (Space → ℝ) → ℝ → ℝ}
    (c : ∀ f : Space → ℝ, Continuous f → ContinuousOn (P f) (Icc 0 10))
    {C : ℝ} (pc : 0 < C)
    (b : ∀ t ∈ Icc (0:ℝ) 10, ∀ f g : Space → ℝ, Continuous f → Continuous g →
      ∀ δ : ℝ, 0 ≤ δ → (∀ p, ‖p‖ < momentumCap → ‖f p - g p‖ ≤ δ) →
        ‖P f t - P g t‖ ≤ δ * C) : Moving P := by
  intro F cf t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε pe
  obtain ⟨a,pa,ha⟩ := Metric.continuousWithinAt_iff.mp
    (c (F t) (test_slice cf t) t ht) _ (half_pos pe)
  have comp := (isCompact_Icc (a := (0:ℝ)) (b := 10)).prod
    (isCompact_closedBall (0:Space) momentumCap)
  have pd := div_pos (half_pos pe) pc
  obtain ⟨d,hd,u⟩ := Metric.uniformContinuousOn_iff.mp
    (comp.uniformContinuousOn_of_continuous cf.continuousOn) _ pd
  refine ⟨min a d,lt_min pa hd,?_⟩
  intro s hs h
  obtain ⟨l,r⟩ := lt_min_iff.mp h
  have small (p) (hp : ‖p‖ < momentumCap) :
      ‖F s p - F t p‖ ≤ ε/2/C := by
    have hp' := mem_closedBall_zero_iff.mpr hp.le
    rw [← dist_eq_norm]
    exact (u (s,p) ⟨hs,hp'⟩ (t,p) ⟨ht,hp'⟩
      (by rw [Prod.dist_eq]; exact max_lt r (by simpa using hd))).le
  have w := b s hs _ _ (test_slice cf s) (test_slice cf t) _ pd.le small
  rw [div_mul_cancel₀ _ pc.ne',← dist_eq_norm] at w
  exact (dist_triangle _ (P (F t) s) _).trans_lt
    ((add_lt_add_of_le_of_lt w (ha hs l)).trans_eq (add_halves ε))

/-- A continuous test is integrable for every finite law on the common ball. -/
theorem ball_integrable {μ : Measure Space} [IsFiniteMeasure μ]
    (s : ∀ᵐ p ∂μ, ‖p‖ < momentumCap) {f : Space → ℝ} (c : Continuous f) :
    Integrable f μ := by
  obtain ⟨C,b⟩ := (isCompact_closedBall (0:Space) momentumCap).exists_bound_of_continuousOn
    c.continuousOn
  exact Integrable.of_bound c.aestronglyMeasurable C
    (s.mono fun p hp => b p (mem_closedBall_zero_iff.mpr hp.le))

/-- Compact support and weak continuity against fixed tests suffice for
joint tests. The uniform mass bound follows by testing the constant one. -/
theorem moving_measure (fin : ∀ t ∈ Icc (0:ℝ) 10, IsFiniteMeasure (ρ t))
    (supp : ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ p ∂ρ t, ‖p‖ < momentumCap)
    (c : ∀ f : Space → ℝ, Continuous f →
      ContinuousOn (fun t => ∫ p, f p ∂ρ t) (Icc 0 10)) :
    Moving (fun f t => ∫ p, f p ∂ρ t) := by
  have cm : ContinuousOn (fun t => (ρ t).real univ) (Icc 0 10) := by
    simpa only [integral_const,smul_eq_mul,mul_one] using c (fun _ => 1) continuous_const
  obtain ⟨C,b⟩ := isCompact_Icc.exists_bound_of_continuousOn cm
  refine moving_of_bound c (lt_max_of_lt_left zero_lt_one : 0 < max 1 C) ?_
  intro t h f g cf cg δ pd d
  have := fin t h
  have a : (ρ t).real univ ≤ max 1 C :=
    le_max_of_le_right ((le_abs_self _).trans (b t h))
  rw [← integral_sub (ball_integrable (supp t h) cf) (ball_integrable (supp t h) cg)]
  exact (norm_integral_le_of_norm_le_const ((supp t h).mono d)).trans
    (mul_le_mul_of_nonneg_left a pd)

/-- Every homogeneous species is weakly continuous against moving tests. -/
theorem SpeciesEquation.moving {Q : (Space → ℝ) → ℝ → ℝ} {m : ℝ}
    (e : SpeciesEquation ρ m Q) :
    Moving (fun f t => ∫ p, f p ∂ρ t) :=
  moving_measure (fun t h => (e.rotation t h).finite)
    (fun t h => (e.rotation t h).supp) (fun _ cf => (e.evolution _ cf).trace)

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
