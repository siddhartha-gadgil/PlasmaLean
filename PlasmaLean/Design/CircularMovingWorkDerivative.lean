/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingShiftFrame

/-! # Time differentiation of shifted weak boundary work -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.AmbientShift
open Filter Topology


open Set Fields Real CoilControl CoilControl.SmoothBoundary
open scoped ContDiff RealInnerProductSpace


variable {i : CurvedFace} {F : ℝ → Space → Space}

private theorem cell_deriv_at {f g : ℝ → Plane → ℝ}
    (cf : ∀ t, Continuous (f t))
    (der : ∀ t q, HasDerivAt (fun s => f s q) (g t q) t)
    (cg : Continuous (Function.uncurry g)) (t : ℝ) :
    HasDerivAt (fun s => SmoothBoundary.cell (f s)) (SmoothBoundary.cell (g t)) t := by
  have d := cell_deriv (f := fun s => f (t+s)) (g := fun s => g (t+s))
    (Eventually.of_forall fun s => cf _)
    (Eventually.of_forall fun s q => by
      simpa only [Function.comp_def,mul_one] using
        (der (t+s) q).comp s ((hasDerivAt_id' s).const_add t))
    (Eventually.of_forall fun s q =>
      (cg.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)).continuousAt)
  have r := (show HasDerivAt (fun s => SmoothBoundary.cell (f (t+s)))
      (SmoothBoundary.cell (g t)) (t-t) by simpa using d).comp (h := fun v => v-t) t
        ((hasDerivAt_id' t).sub_const t)
  simpa only [Function.comp_def,mul_one,add_sub_cancel] using r

/-- Each time jet along the face is differentiable with the expected next jet. -/
theorem RegularTangent.jet_derivative (r : RegularTangent i F) (n : ℕ) (q : Plane) (t : ℝ) :
    HasDerivAt (fun v => jet n F v (i.toTestFace.map q))
      (jet (n+1) F t (i.toTestFace.map q)) t := by
  have c : ContDiff ℝ ∞ (fun v => jet n F v (i.toTestFace.map q)) :=
    (r.jets n).smooth.comp (contDiff_id.prodMk contDiff_const)
  simpa only [jet,iteratedDeriv_succ] using (c.differentiable (by simp) t).hasDerivAt

/-- Differentiate the weak work against a fixed gradient, at arbitrary time
and order. Compactness of the angular cell gives local domination. -/
theorem RegularTangent.work_derivative (r : RegularTangent i F) (n : ℕ)
    {h : Plane → ℝ} (ch : Continuous h) {u : Space → ℝ} (cu : ContDiff ℝ 2 u) (t : ℝ) :
    HasDerivAt (fun v => shapeWork i (jet n F v) h (gradient u))
      (shapeWork i (jet (n+1) F t) h (gradient u)) t := by
  let G := fun (m : ℕ) (v : ℝ) (q : Plane) =>
    i.area q * h q * ⟪gradient u (i.toTestFace.map q),jet m F v (i.toTestFace.map q)⟫
  have ca : Continuous (fun q : Plane => i.area q * h q) := (jac_cont i.toClockFace).mul ch
  have cb : Continuous (fun q : Plane => gradient u (i.toTestFace.map q)) :=
    (gradient_test cu).1.continuous.comp i.ak.continuous
  have c (m : ℕ) : Continuous (Function.uncurry (G m)) := by
    unfold Function.uncurry G
    exact (ca.comp continuous_snd).mul ((cb.comp continuous_snd).inner (r.jets m).smooth.continuous)
  have slice (v : ℝ) : Continuous (G n v) :=
    ca.mul (cb.inner ((r.jets n).slice v).continuous)
  change HasDerivAt (fun v => SmoothBoundary.cell (G n v)) (SmoothBoundary.cell (G (n+1) t)) t
  refine cell_deriv_at slice ?_ (c (n+1)) t
  intro v q
  exact (((innerSL ℝ (gradient u (i.toTestFace.map q))).hasFDerivAt.comp_hasDerivAt v
    (r.jet_derivative n q v)).const_mul (i.area q * h q))

end PlasmaLean.Circular.Construction.Flow.Persist.AmbientShift
