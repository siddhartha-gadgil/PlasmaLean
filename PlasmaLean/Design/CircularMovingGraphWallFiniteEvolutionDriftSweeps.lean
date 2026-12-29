/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftRamp

/-! # Opposite divergence in the two sweeps of a core line -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

namespace Drift
open Interior

variable {Ω D E : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B : Space → Space} {x : Space}
    {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space}

variable {φ : Space → ℝ} {c : Space} {T : ℝ}

variable {R : ℝ}

theorem Cut.ends (d : Cut φ D E) (hc : c ≠ 0) (o : 0 < R) (m : E ⊆ ball x R) :
    fraction φ (x + (R/‖c‖) • c) = 0 ∧ fraction φ (x + (-(R/‖c‖)) • c) = 0 := by
  have r := div_pos o (norm_pos_iff.mpr hc)
  have b (t : ℝ) (e : |t| = R/‖c‖) : fraction φ (x + t • c) = 0 := by
    apply fraction_zero
    intro n
    have a := Metric.mem_ball.mp (m (d.shell n))
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,e,
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hc)] at a
    exact lt_irrefl _ a
  exact ⟨b _ (abs_of_pos r),b _ ((abs_neg _).trans (abs_of_pos r))⟩

/-- The two slopes have exactly opposite values for every nonzero
velocity and every chosen enclosing radius. No derivative bounds on the
separating coordinate are needed. -/
theorem Cut.divergence (d : Cut φ D E) (hx : x ∈ closure D) (hc : c ≠ 0)
    (o : 0 < R) (m : E ⊆ ball x R) :
    (∃ y ∈ E \ closure D, ramp φ c y ≠ 0 ∧ fieldDiv (ramp φ c) y = -(‖c‖/R)) ∧
    (∃ y ∈ E \ closure D, ramp φ c y ≠ 0 ∧ fieldDiv (ramp φ c) y = ‖c‖/R) := by
  let f := fun t : ℝ => fraction φ (x + t • c)
  let g := fun t : ℝ => fieldDiv (ramp φ c) (x + t • c)
  have h : ∀ t, HasDerivAt f (g t) t := d.line _ _
  have a : Continuous f := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  have p := norm_pos_iff.mpr hc
  have r := div_pos o p
  have q := div_pos p o
  obtain ⟨α,β⟩ := d.ends hc o m
  have z : f 0 = 1 := by simpa [f] using d.fraction_one hx
  obtain ⟨t,_,b⟩ := exists_hasDerivAt_eq_slope f g r a.continuousOn (fun u _ => h u)
  obtain ⟨s,_,j⟩ := exists_hasDerivAt_eq_slope f g (neg_neg_of_pos r) a.continuousOn
    (fun u _ => h u)
  rw [z,show f _ = 0 from α,sub_zero,zero_sub,neg_div,one_div,inv_div] at b
  rw [z,show f _ = 0 from β,zero_sub,neg_neg,sub_zero,one_div,inv_div] at j
  have l := d.where_div (show g t ≠ 0 from b.trans_ne (neg_ne_zero.mpr q.ne'))
  have k := d.where_div (show g s ≠ 0 from j.trans_ne q.ne')
  exact ⟨⟨_,l.1,l.2,b⟩,_,k.1,k.2,j⟩

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
