/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRecoverTrace

/-! # Recovering pointwise normal traces from the weak equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Fields MeasureTheory Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum Fields.QSRank
open scoped RealInnerProductSpace ContDiff

variable {D K : Set Space} {φ : Space → ℝ} {i o : CurvedFace} {h : AnglePoint → ℝ}

namespace ShapeDerivative

variable {U : Set Space} {k : AnglePoint → ℝ}

theorem recover_div (mu : MeasurableSet U) (sub : U ⊆ D) (a : HarmonicSide D)
    (c : ContDiff ℝ 1 φ) :
    (∫ x in U, ⟪a.Y x,gradient φ x⟫) = ∫ x in U, fieldDiv (φ • a.Y) x := by
  apply setIntegral_congr_fun mu
  intro x hx
  change ⟪a.Y x,gradient φ x⟫ = fieldDiv (fun y => φ y • a.Y y) x
  rw [fieldDiv_smul (c.differentiable one_ne_zero x) (a.cy.differentiable one_ne_zero x),
    a.harm x (sub hx),mul_zero,add_zero,QSRank.along,real_inner_comm,inner_gradient_left]

theorem off_face {B : Space → Space} (cur : ChartCurrent i B h)
    (a : HarmonicSide D) (c : ContDiff ℝ 1 φ) (z : EqOn φ 0 (range i.toTestFace.map)) :
    (∫ q, flux i (φ • a.Y) q ∂cellMeasure) = 0 ∧ shapeWork i B h (gradient φ) = 0 := by
  have e : φ ∘ i.toTestFace.map = 0 := funext fun q => z (mem_range_self q)
  obtain ⟨u,v,_,_,_,_,push⟩ := cur
  have r (q) : i.area q * h q * ⟪gradient φ (i.toTestFace.map q),B (i.toTestFace.map q)⟫ = 0 := by
    rw [← real_inner_smul_right,push,inner_gradient_left]
    have d := fderiv_comp q (c.differentiable one_ne_zero (i.toTestFace.map q))
      (show DifferentiableAt ℝ i.toTestFace.map q from (i.ak q trivial).differentiableAt)
    rw [← ContinuousLinearMap.comp_apply,← d,e]
    simp
  rw [test_flux i a c,e,zero_mul,shapeWork]
  simp_rw [r]
  simp [cell]

/-- Classical representatives of the three weak responses automatically have
all four prescribed normal traces. -/
def of_weak (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (ch : ContDiff ℝ 2 h) (ph : Periodic h) (ck : ContDiff ℝ 2 k) (pk : Periodic k)
    (a : HarmonicSide (closure (core i.R i.z)))
    (b : HarmonicSide (closure (core o.R o.z) \ core i.R i.z))
    (d : HarmonicSide (core o.R o.z)ᶜ)
    (finite : MemLp d.Y 2 (volume.restrict (core o.R o.z)ᶜ))
    (ea : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫ x in core i.R i.z, ⟪a.Y x,gradient φ x⟫) = shapeWork i i.X h (gradient φ))
    (eb : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫ x in core o.R o.z \ core i.R i.z, ⟪b.Y x,gradient φ x⟫) =
        shapeWork o o.X k (gradient φ) - shapeWork i i.Y h (gradient φ))
    (ed : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫ x in (core o.R o.z)ᶜ, ⟪d.Y x,gradient φ x⟫) = -shapeWork o o.Y k (gradient φ)) :
    ShapeDerivative i o h k := by
  have ix := ChartCurrent.inner_field i ch ph
  have iy := ChartCurrent.outer_field i ch ph
  have ox := ChartCurrent.inner_field o ck pk
  have oy := ChartCurrent.outer_field o ck pk
  have si : IsClosed (range i.toTestFace.map) := i.emb.periodicTorus.isCompact_range_torusMap.isClosed
  have so : IsClosed (range o.toTestFace.map) := o.emb.periodicTorus.isCompact_range_torusMap.isClosed
  have sep : Disjoint (range i.toTestFace.map) (range o.toTestFace.map) := by
    apply disjoint_left.mpr
    intro x hx
    have m : x ∈ closure (core i.R i.z) := by
      rw [i.closure_core_eq oi]
      exact .inr hx
    exact pathComponentIn_subset (nest m)
  have shell (φ : Space → ℝ) (cφ : ContDiff ℝ 2 φ) (kf : HasCompactSupport φ) :
      (∫ q, flux i (φ • b.Y) q ∂cellMeasure) - (∫ q, flux o (φ • b.Y) q ∂cellMeasure) =
        shapeWork o o.X k (gradient φ) - shapeWork i i.Y h (gradient φ) := by
    have c : ContDiff ℝ 1 φ := cφ.of_le (by norm_num)
    have e := eb φ cφ kf
    rw [recover_div (shell_measurable i o) (shell_subset i o) b c,
      shell_gauss i o oi oo ci co axis nest (show ContDiff ℝ 1 (φ • b.Y) from c.smul b.cy)] at e
    exact e
  refine ⟨a,b,d,finite,recover_trace ix isClosed_empty (disjoint_empty _) ?_,
    recover_trace iy so sep ?_,recover_trace ox si sep.symm ?_,
    recover_trace oy isClosed_empty (disjoint_empty _) ?_⟩
  · intro φ cφ kf _
    have c : ContDiff ℝ 1 φ := cφ.of_le (by norm_num)
    have e := ea φ cφ kf
    rw [recover_div (core_measurable i) subset_closure a c,
      core_gauss i oi axis ci (show ContDiff ℝ 1 (φ • a.Y) from c.smul a.cy)] at e
    exact (neg_eq_iff_eq_neg.mp e)
  · intro φ cφ kf z
    obtain ⟨f,g⟩ := off_face ox b (cφ.of_le (by norm_num)) z
    have e := shell φ cφ kf
    rw [f,g] at e
    linarith
  · intro φ cφ kf z
    obtain ⟨f,g⟩ := off_face iy b (cφ.of_le (by norm_num)) z
    have e := shell φ cφ kf
    rw [f,g] at e
    linarith
  · intro φ cφ kf _
    have c : ContDiff ℝ 1 φ := cφ.of_le (by norm_num)
    have e := ed φ cφ kf
    rw [recover_div (core_measurable o).compl (Set.Subset.refl _) d c,
      exterior_gauss o oo (nest (subset_closure axis)) co
        (show ContDiff ℝ 1 (φ • d.Y) from c.smul d.cy) kf.smul_right] at e
    exact e

end ShapeDerivative
end PlasmaLean.Circular.CoilControl.SmoothBoundary
