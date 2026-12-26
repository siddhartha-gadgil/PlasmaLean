/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOperatorDecay

/-! # Recover a constant angular derivative from the two linearized fluxes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Real Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum
open scoped RealInnerProductSpace



open Newton

private theorem row_rule {r s u v h : Label} (dr : Differentiable ℝ r)
    (ds : Differentiable ℝ s) (du : Differentiable ℝ u) (dv : Differentiable ℝ v)
    (dh : Differentiable ℝ h) (c : ℝ) (eq : ∀ x, r x * u x + s x * v x = c * h x)
    (q d : AnglePoint) :
    r q * fderiv ℝ u q d + s q * fderiv ℝ v q d +
    u q * fderiv ℝ r q d + v q * fderiv ℝ s q d = c * fderiv ℝ h q d := by
  have e : r*u + s*v = (fun _ => c) * h := funext eq
  have p := congrArg (fun w : Label => fderiv ℝ w q d) e
  rw [fderiv_add ((dr q).mul (du q)) ((ds q).mul (dv q)),
    fderiv_mul (dr q) (du q),fderiv_mul (ds q) (dv q),
    fderiv_mul (differentiableAt_const _) (dh q)] at p
  simp only [add_apply,smul_apply,smul_eq_mul,fderiv_const_apply,zero_apply,mul_zero,add_zero] at p
  linarith

def frameRemainder (i : CurvedFace) (r s : Label) (q : AnglePoint) :=
  fderiv ℝ r q (i.U q) + fderiv ℝ s q (i.V q)

theorem ShapeTrace.recover {i : CurvedFace} {h r s : Label} {X Y : Space → Space}
    (tx : ShapeTrace i i.X h X) (ty : ShapeTrace i i.Y h Y)
    (dh : Differentiable ℝ h) (dr : Differentiable ℝ r) (ds : Differentiable ℝ s)
    (d : AnglePoint) (frame : ∀ q, i.area q • (r q • i.U q + s q • i.V q) = d)
    (q : AnglePoint) :
    fderiv ℝ h q d = r q * flux i X q + s q * flux i Y q +
      i.area q * h q * frameRemainder i r s q := by
  obtain ⟨u,v,cu,_,cv,_,ux,fx⟩ := tx
  obtain ⟨w,z,cw,_,cz,_,wy,fy⟩ := ty
  have ex (p) : u p • ((1,1) : AnglePoint) + v p • (0,1) = (i.area p * h p) • i.U p := by
    apply (show Function.Injective (fderiv ℝ i.toTestFace.map p) from i.emb.immersion p)
    rw [← ux,map_smul,i.components.1]
  have ey (p) : w p • ((1,1) : AnglePoint) + z p • (0,1) = (i.area p * h p) • i.V p := by
    apply (show Function.Injective (fderiv ℝ i.toTestFace.map p) from i.emb.immersion p)
    rw [← wy,map_smul,i.components.2]
  have parts (p) : r p * u p + s p * w p = d.1 * h p ∧
      r p * v p + s p * z p = (d.2-d.1) * h p := by
    have a := ex p
    have b := ey p
    rw [← frame p]
    simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,mul_one,mul_zero,add_zero] at a b ⊢
    rw [show v p = (i.area p*h p)*(i.U p).2 - u p from by linarith [a.2],
      show z p = (i.area p*h p)*(i.V p).2 - w p from by linarith [b.2],a.1,b.1]
    constructor <;> ring
  have t := row_rule dr ds (cu.differentiable one_ne_zero) (cw.differentiable one_ne_zero)
    dh d.1 (fun p => (parts p).1) q (1,1)
  have j := row_rule dr ds (cv.differentiable one_ne_zero) (cz.differentiable one_ne_zero)
    dh (d.2-d.1) (fun p => (parts p).2) q (0,1)
  have dx := congrArg (fderiv ℝ r q) (ex q)
  have dy := congrArg (fderiv ℝ s q) (ey q)
  have dd := congrArg (fderiv ℝ h q) (show d.1 • ((1,1) : AnglePoint) +
      (d.2-d.1) • (0,1) = d by ext <;> simp)
  simp only [map_add,map_smul,smul_eq_mul] at dx dy dd
  simp only [fx,fy,Pi.add_apply,along,frameRemainder]
  linarith

end PlasmaLean.Circular.CoilControl.SmoothBoundary
