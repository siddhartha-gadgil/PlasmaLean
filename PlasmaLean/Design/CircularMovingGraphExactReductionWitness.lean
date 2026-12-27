/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphExactReduction

/-! # Concrete finite test and realizable negative directions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open MeasureTheory PhaseData Frequency CoilControl CoilControl.SmoothBoundary Metric Stress

variable {K : Set Space} {n : ℕ} {j : Jet K n} {A B D E : Map3} {l : ℝ}

variable {v : TraceVacuum l j A B D E} {H : Space → Space} {N M : Map3}
    {μ γ p q : ℝ} {hc : ContinuousOn H K} {L : Finset FaceMode}

open Matrix

/-- Every negative direction of the finite matrix lifts to a negative motion
at the prescribed trace, even when no motion attains the reduced infimum. -/
theorem ExactReduction.matrix_test (d : ExactReduction v H N M μ γ p q hc L) :
    let T := lowTrace v H N M hc L
    let b := Module.finBasis ℝ T.range
    ∃ R : Matrix (Fin (Module.finrank ℝ T.range)) (Fin (Module.finrank ℝ T.range)) ℝ,
      R.IsSymm ∧
      (∀ y, b.equivFun y ⬝ᵥ (R *ᵥ b.equivFun y) = Reduction.lower T.rangeRestrict
        (fun u => action v H N M μ γ p q u.val) y) ∧
      (R.PosSemidef ↔ ∀ u, Admissible v H N M u → 0 ≤ action v H N M μ γ p q u) ∧
      (∀ z, z ⬝ᵥ (R *ᵥ z) < 0 → ∃ u : motions v H N M hc,
        T u = (b.equivFun.symm z).val ∧ action v H N M μ γ p q u.val < 0) := by
  intro T b
  obtain ⟨F,eq,approx,iff⟩ := d
  refine ⟨F.toMatrix b, QuadraticForm.isSymm_toMatrix b F, ?_,
    (Reduction.matrix_psd_iff b F).trans iff, ?_⟩
  · exact fun y => (Reduction.matrix_repr b F y).symm.trans (eq y)
  intro z hz
  have neg : F (b.equivFun.symm z) < 0 := by
    rw [Reduction.matrix_repr b F, LinearEquiv.apply_symm_apply]
    exact hz
  obtain ⟨u,e,a⟩ := approx _ _ (neg_pos.mpr neg)
  rw [add_neg_cancel] at a
  exact ⟨u,e,a⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
