/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFrameGeometry

/-! # Holomorphic components of the graph correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open PlasmaLean.Circular.CoilControl.Newton Metric

variable {P : Angles → Angles} {X : ℂ → Angles} {q : Angles → ℂ} {Ω b M : ℝ}

theorem Geometry.deriv_hol (h : Geometry P X q Ω b M) {z : ℂ} (hz : |z.im| < b) :
    DifferentiableAt ℂ (deriv X) z := by
  have op : IsOpen {t : ℂ | |t.im| < b} := isOpen_lt Complex.continuous_im.abs continuous_const
  have d : DifferentiableOn ℂ X {t : ℂ | |t.im| < b} :=
    fun t ht => (h.hol t ht).differentiableWithinAt
  exact (d.analyticAt (op.mem_nhds hz)).deriv.differentiableAt

theorem Geometry.forcing_hol (h : Geometry P X q Ω b M)
    (dq : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ q (X z)) {z : ℂ} (hz : |z.im| < b) :
    DifferentiableAt ℂ (forcing P X q Ω) z := by
  have hy : |(z+(Ω:ℂ)).im| < b := by simpa using hz
  have dy : DifferentiableAt ℂ (fun w : ℂ => w+Ω) z := by fun_prop
  have d := (h.deriv_hol hy).comp z dy
  have c := (dq _ hy).comp z ((h.hol _ hy).comp z dy)
  have e := ((h.ret _ hz).comp z (h.hol _ hz)).sub ((h.hol _ hy).comp z dy)
  have a := e.fst.div d.fst (h.regular _ hy)
  exact a.prodMk (((e.snd.sub (a.mul d.snd)).mul d.fst).div c (h.nonzero _ hy))

theorem Geometry.transverse_hol (h : Geometry P X q Ω b M)
    (dq : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ q (X z)) {z : ℂ} (hz : |z.im| < b) :
    DifferentiableAt ℂ (fun t => transverse (deriv X t) (q (X t))) z := by
  exact (differentiableAt_const _).prodMk
    (((dq _ hz).comp z (h.hol _ hz)).div (h.deriv_hol hz).fst (h.regular _ hz))

theorem Geometry.torsion_hol (h : Geometry P X q Ω b M)
    (dq : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ q (X z))
    (dp : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ (fderiv ℂ P) (X z))
    {z : ℂ} (hz : |z.im| < b) : DifferentiableAt ℂ (torsion P X q Ω) z := by
  have hy : |(z+(Ω:ℂ)).im| < b := by simpa using hz
  have dy : DifferentiableAt ℂ (fun w : ℂ => w+Ω) z := by fun_prop
  have d := (h.deriv_hol hy).comp z dy
  exact (((dp _ hz).comp z (h.hol _ hz)).clm_apply (h.transverse_hol dq hz)).fst.div
    d.fst (h.regular _ hy)

theorem Geometry.update_hol (h : Geometry P X q Ω b M)
    (dq : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ q (X z))
    {ξ η : ℂ → ℂ} {z : ℂ} (hz : |z.im| < b) (dx : DifferentiableAt ℂ ξ z)
    (dy : DifferentiableAt ℂ η z) : DifferentiableAt ℂ (update X (moving X q) ξ η) z := by
  exact (h.hol _ hz).add ((dx.smul (h.deriv_hol hz)).add (dy.smul (h.transverse_hol dq hz)))

end PlasmaLean.Circular.Construction.Flow.RotationSeries
