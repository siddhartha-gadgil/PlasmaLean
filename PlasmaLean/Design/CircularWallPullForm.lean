/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallLocalForm
public import PlasmaLean.Design.CircularWallRadialExact

/-! # Pullback of a closed shell test along a periodic chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter Topology
open scoped RealInnerProductSpace

theorem ClosedTest.pull_form {D : Set Space} {Y : Space → Space} (c : ClosedTest D Y)
    {S : Set BoxPoint} {Q : BoxPoint → Space} (cq : ContDiff ℝ 1 Q) (ang : Angles Q)
    (sub : MapsTo Q S D) :
    ∃ A : BoxForm, Angles A ∧ ContinuousOn A S ∧
      (∀ p ∈ S, ∃ f : BoxPoint → ℝ, ∀ᶠ q in 𝓝 p, HasFDerivAt f (A q) q) ∧
      ∀ p w, A p w = inner ℝ (Y (Q p)) (fderiv ℝ Q p w) := by
  let A : BoxForm := fun p => (innerSL ℝ (Y (Q p))).comp (fderiv ℝ Q p)
  have shift (d : BoxPoint) (e : ∀ p, Q (p+d) = Q p) (p : BoxPoint) : A (p+d) = A p := by
    unfold A
    rw [e,← fderiv_comp_add_right,funext e]
  refine ⟨A,⟨?_,?_⟩,?_,?_,fun _ _ => rfl⟩
  · intro s a v
    simpa using shift (0,2*π,0) (by rintro ⟨s,a,v⟩; simpa using ang.1 s a v) (s,a,v)
  · intro s a v
    simpa using shift (0,0,2*π) (by rintro ⟨s,a,v⟩; simpa using ang.2 s a v) (s,a,v)
  · obtain ⟨U,_,inc,cy,_⟩ := c
    have h := (cy.continuousOn.mono inc).comp cq.continuous.continuousOn sub
    exact ((innerSL ℝ (E := Space)).continuous.comp_continuousOn h).clm_comp
      (cq.continuous_fderiv one_ne_zero).continuousOn
  · intro p hp
    obtain ⟨f,hf⟩ := c.local_form (Q p) (sub hp)
    refine ⟨f ∘ Q,?_⟩
    filter_upwards [(cq.continuous.continuousAt (x := p)).eventually hf] with q hq
    have df : HasFDerivAt f (innerSL ℝ (Y (Q q))) (Q q) := by
      have e : fderiv ℝ f (Q q) = innerSL ℝ (Y (Q q)) :=
        ContinuousLinearMap.ext fun v => (hq v).1
      rw [← e]
      exact (hq 0).2.hasFDerivAt
    exact df.comp q (cq.differentiable one_ne_zero q).hasFDerivAt

end Persist

end PlasmaLean.Circular.Construction.Flow
