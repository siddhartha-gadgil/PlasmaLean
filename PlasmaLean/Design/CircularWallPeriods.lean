/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCollapse

/-! # The exact and period parts of a pulled-back winding trace -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric MeasureTheory Filter Topology

open MeasureTheory

open scoped RealInnerProductSpace

theorem period_split {K X : Map3} {t x r b : ℝ} (tr : WindingTrace K X t x r b)
    (ak : AnalyticOnNhd ℝ K univ) (L : ℝ) :
    ∃ u : ℝ × Plane → ℝ, AnalyticOnNhd ℝ u univ ∧
      (∀ s a v, u (s,a+2*π,v) = u (s,a,v)) ∧ (∀ s a v, u (s,a,v+2*π) = u (s,a,v)) ∧
      ∀ p w : ℝ × Plane, inner ℝ (L • tr.X p.2)
        (fderiv ℝ (fun z : ℝ × Plane => K z.2) p w) =
          fderiv ℝ u p w + (L*b*w.2.1 + L*tr.c*w.2.2) := by
  let A := b • ContinuousLinearMap.fst ℝ ℝ ℝ + tr.c • ContinuousLinearMap.snd ℝ ℝ ℝ
  have e (z : Plane) : A z = b*z.1 + tr.c*z.2 := rfl
  let u := fun p : ℝ × Plane => L • (tr.F p.2 - A p.2)
  refine ⟨u,?_,?_,?_,?_⟩
  · intro p _
    exact (analyticAt_const (v := L)).smul (((tr.af p.2 trivial).sub (A.analyticAt _)).comp analyticAt_snd)
  · intro s a v
    simp only [u,tr.fx,e,smul_eq_mul]
    ring
  · intro s a v
    simp only [u,tr.fu,e,smul_eq_mul]
    ring
  intro p w
  have d := (ContinuousLinearMap.snd ℝ ℝ Plane).hasFDerivAt (x := p)
  have dk := (ak p.2 trivial).differentiableAt.hasFDerivAt.comp p d
  have du := ((((tr.af p.2 trivial).differentiableAt.hasFDerivAt).sub
    A.hasFDerivAt).comp p d).const_smul L
  change ⟪L • tr.X p.2,fderiv ℝ (K ∘ (Prod.snd : ℝ × Plane → Plane)) p w⟫ =
    fderiv ℝ (L • ((tr.F - ⇑A) ∘ (Prod.snd : ℝ × Plane → Plane))) p w + _
  rw [dk.fderiv,du.fderiv,real_inner_smul_left]
  change L * ⟪tr.X p.2,fderiv ℝ K p.2 w.2⟫ =
    L * (fderiv ℝ tr.F p.2 w.2 - A w.2) + _
  rw [tr.dual,e]
  ring

end Persist

end PlasmaLean.Circular.Construction.Flow
