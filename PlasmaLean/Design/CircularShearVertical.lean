/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularIterationPrepared

/-! # Real vertical derivative and tangent of a complex extension -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Set Filter Topology PlasmaLean.Circular.CoilControl.Newton

private theorem deriv_real_pair {F : ℝ → Angles} {v : Angles} {t : ℝ}
    (d : HasDerivAt F v t) (real : ∀ᶠ x in 𝓝 t, RealPair (F x)) : RealPair v := by
  constructor
  · have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t d.fst
    exact h.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq (real.mono fun _ h => h.1))
  · have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t d.snd
    exact h.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq (real.mono fun _ h => h.2))

theorem real_vertical {P : Angles → Angles} {Q : Plane → Plane}
    (agree : ∀ x : Plane, x.2 ∈ Icc 1 5 → P (embedPoint x) = embedPoint (Q x))
    (x y : ℝ) (hy : y ∈ Ioo (1:ℝ) 5) (dp : DifferentiableAt ℂ P (embedPoint (x,y))) :
    RealPair (fderiv ℂ P (embedPoint (x,y)) (0,1)) ∧
    (fderiv ℂ P (embedPoint (x,y)) (0,1)).1.re = deriv (fun t => (Q (x,t)).1) y := by
  have du : HasDerivAt (fun t : ℝ => embedPoint (x,t)) ((0,1) : Angles) y := by
    simpa [embedPoint] using (hasDerivAt_const y (x:ℂ)).prodMk
      (Complex.ofRealCLM.hasFDerivAt (x := y)).hasDerivAt
  have d := (dp.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y du
  have eq : ∀ᶠ t in 𝓝 y, P (embedPoint (x,t)) = embedPoint (Q (x,t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    exact agree _ (Ioo_subset_Icc_self ht)
  constructor
  · apply deriv_real_pair d
    filter_upwards [eq] with t ht
    rw [Function.comp_apply,ht]
    exact ⟨rfl,rfl⟩
  · have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y d.fst
    symm
    apply HasDerivAt.deriv
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [eq] with t ht
    change (Q (x,t)).1 = (P (embedPoint (x,t))).1.re
    rw [ht]
    rfl

theorem real_tangent {X : ℂ → Angles} (real : ∀ t : ℝ, RealPair (X t))
    (t : ℝ) (hx : DifferentiableAt ℂ X t) : RealPair (deriv X t) := by
  have d := (hx.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
    (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
  exact deriv_real_pair d (Eventually.of_forall real)

end PlasmaLean.Circular.Construction.Flow.RotationSeries
