/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorCohomMean

/-! # Periodic angular Jacobians integrate to zero -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

namespace Predictor

variable {f g : Newton.Angular} {s A B : ℝ}

theorem congr_mean (h : ∀ x y : ℝ, f (x,y) = g (x,y)) :
    mean f = mean g := by simp only [mean_formula,h]

theorem sub_mean (c : ctrace f) (d : ctrace g) :
    mean (fun z => f z - g z) = mean f - mean g := by
  have neg : mean (fun z => -g z) = -mean g := by simpa using mean_mul (-1) g
  simp only [sub_eq_add_neg,mean_add (f := f) (g := fun z => -g z) c d.neg,neg]

theorem periodic (hf : StripFunction s A f) (ps : 0 < s) : Periodic f :=
  ⟨fun _ _ => hf.smooth (by simp [Newton.strip,ps]) 1,hf.pa,hf.pu⟩

theorem periodic_derivative (hf : StripFunction s A f) (ps : 0 < s) (v : Newton.Angles) :
    Periodic (fun z => fderiv ℂ f z v) := by
  constructor
  · intro x y
    have hz : ((x:ℂ),(y:ℂ)) ∈ Newton.strip s := by simp [Newton.strip,ps]
    exact ((hf.second hz).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  · intro x y
    have u : (fun z : Newton.Angles => f (z+((2*π,0):Newton.Angles))) = f := by
      funext z
      obtain ⟨x,y⟩ := z
      simpa [Prod.mk_add_mk] using hf.pa x y
    rw [show (x+2*π,y) = (x,y) + ((2*π,0):Newton.Angles) by simp,
      ← fderiv_comp_add_right,u]
  intro x y
  have u : (fun z : Newton.Angles => f (z+((0,2*π):Newton.Angles))) = f := by
    funext z
    obtain ⟨x,y⟩ := z
    simpa [Prod.mk_add_mk] using hf.pu x y
  rw [show (x,y+2*π) = (x,y) + ((0,2*π):Newton.Angles) by simp,
    ← fderiv_comp_add_right,u]

theorem mixed (hf : StripFunction s A f) {z : Newton.Angles} (hz : z ∈ Newton.strip s) :
    dx (dt f) z = dt (dx f) z := by
  have d := ((hf.second hz).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have sym := (hf.second hz).isSymmSndFDerivAt (by simp)
  unfold dx dt
  rw [fderiv_clm_apply d (differentiableAt_const _),
    fderiv_clm_apply d (differentiableAt_const _)]
  simpa using sym (1,0) (0,1)

theorem Periodic.mul (hf : Periodic f) (hg : Periodic g) : Periodic (fun z => f z*g z) :=
  ⟨fun x y => (hf.smooth x y).mul (hg.smooth x y),
    fun x y => by rw [hf.pa,hg.pa],fun x y => by rw [hf.pu,hg.pu]⟩

theorem Periodic.diff (hf : Periodic f) (x y : ℝ) :
    DifferentiableAt ℂ f (x,y) := (hf.smooth x y).differentiableAt one_ne_zero

theorem determinant (hf : StripFunction s A f) (hg : StripFunction s B g) (ps : 0 < s) :
    mean (fun z => dx f z * dt g z - dt f z * dx g z) = 0 := by
  have pf := periodic hf ps
  have qt : Periodic (dt g) := periodic_derivative hg ps _
  have qx : Periodic (dx g) := periodic_derivative hg ps _
  have pt := pf.mul qt
  have px := pf.mul qx
  refine (congr_mean (g := fun z =>
    dx (fun p => f p * dt g p) z - dt (fun p => f p * dx g p) z) ?_).trans ?_
  · intro x y
    have eq := mixed hg (z := (x,y)) (by simp [Newton.strip,ps])
    have dtg := qt.diff x y
    have dxg := qx.diff x y
    unfold dx dt at eq ⊢
    unfold dx at dxg
    unfold dt at dtg
    rw [fderiv_fun_mul (pf.diff x y) dtg, fderiv_fun_mul (pf.diff x y) dxg]
    simp [eq]
    ring
  rw [sub_mean (f := dx _) (g := dt _) (pt.derivative (1,0)) (px.derivative (0,1)),pt.mx,px.mt,
    sub_zero]

end Predictor


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
