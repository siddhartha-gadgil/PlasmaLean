/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLiftSlice

/-! # Real angular derivatives and the momentum quotient -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

def embedPoint (z : ℝ × ℝ) : Angles := (z.1,z.2)

private theorem real_axes {s : ℝ} {f : Angular} (hs : 0 < s)
    (sm : ∀ z ∈ strip s, ContDiffAt ℂ 2 f z) (re : RealTrace f) (z : ℝ × ℝ) :
    (fderiv ℂ f (embedPoint z) (0,1)).im = 0 ∧
    (fderiv ℂ f (embedPoint z) (1,0)).im = 0 := by
  obtain ⟨x,y⟩ := z
  have df := ((sm (x,y) (by simp [strip,hs])).differentiableAt
    (by norm_num)).hasFDerivAt.restrictScalars ℝ
  constructor
  · have du : HasDerivAt (fun t : ℝ => ((x:ℂ),(t:ℂ))) ((0,1) : Angles) y := by
      simpa using (hasDerivAt_const y (x:ℂ)).prodMk
        (Complex.ofRealCLM.hasFDerivAt (x := y)).hasDerivAt
    have hu := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (df.comp_hasDerivAt y du)
    exact hu.unique ((hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => re x t))
  · have da : HasDerivAt (fun t : ℝ => ((t:ℂ),(y:ℂ))) ((1,0) : Angles) x := by
      simpa using (Complex.ofRealCLM.hasFDerivAt (x := x)).hasDerivAt.prodMk
        (hasDerivAt_const x (y:ℂ))
    have ha := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (df.comp_hasDerivAt x da)
    exact ha.unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => re t y))

theorem Labels.derivatives_real {s : ℝ} {g : Labels} (hs : 0 < s) (sm : g.Smooth s)
    (re : g.real) (z : ℝ × ℝ) :
    let v := g.state (embedPoint z)
    v.1.im = 0 ∧ v.2.1.im = 0 ∧ v.2.2.1.im = 0 ∧ v.2.2.2.1.im = 0 ∧ v.2.2.2.2.im = 0 := by
  obtain ⟨u,a⟩ := real_axes hs sm.x re.1 z
  exact ⟨re.1 z.1 z.2,u,a,real_axes hs sm.w re.2 z⟩

theorem Labels.slice_state {s : ℝ} {g : Labels} (hs : 0 < s) (sm : g.Smooth s)
    (re : g.real) (z : ℝ × ℝ) :
    let v := g.state (embedPoint z)
    (Newton.state (slice g.X) (slice g.W) z).2 = (v.2.2.2.2/v.2.2.1).re := by
  have cast {w : ℂ} (hw : w.im = 0) : (w.re : ℂ) = w := by exact Complex.ext rfl hw.symm
  obtain ⟨_,_,xa,_,wa⟩ := Labels.derivatives_real hs sm re z
  simp only [Newton.state, slice_deriv hs sm.x, slice_deriv hs sm.w,
    Complex.ofReal_one, Complex.ofReal_zero]
  let v := g.state (embedPoint z)
  change v.2.2.2.2.re / v.2.2.1.re = (v.2.2.2.2/v.2.2.1).re
  exact (congrArg Complex.re ((Complex.ofReal_div v.2.2.2.2.re v.2.2.1.re).trans
    (congrArg₂ (· / ·) (cast wa) (cast xa))))

end PlasmaLean.Circular.CoilControl.Newton
