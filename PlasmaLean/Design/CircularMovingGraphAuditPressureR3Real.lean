/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Regular

/-! # Reality using only the local real trace of the Hamiltonian -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

variable {s ρ K : ℝ} {H : Hamiltonian} {g : Labels}

private theorem real_part {w : Phase} (h : ∀ v ∈ ball w ρ, DifferentiableAt ℂ H v)
    (r : ∀ v ∈ ball w ρ, v.1.im = 0 → v.2.1.im = 0 → v.2.2.im = 0 → (H v).im = 0) :
    ∀ v ∈ ball w ρ, v.1.im = 0 → v.2.1.im = 0 → v.2.2.im = 0 → (part H v).im = 0 := by
  rintro ⟨u,x,p⟩ m e f a
  change p.im = 0 at a
  have b : (p.re:ℂ) = p := Complex.ext rfl a.symm
  let t := p.re
  change (t:ℂ) = p at b
  rw [← b] at m ⊢
  have d := (h _ m).hasFDerivAt.restrictScalars ℝ
  have c : HasDerivAt (fun y : ℝ => (u,x,(y:ℂ))) ((0,0,1) : Phase) t := by
    simpa using (hasDerivAt_const t u).prodMk ((hasDerivAt_const t x).prodMk
      (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt)
  have k := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (d.comp_hasDerivAt t c)
  rw [part_eq (h _ m)]
  apply k.unique
  apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [c.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds m)] with y hy
  exact r (u,x,y) hy e f rfl

theorem Test.real (a : Test) (c : Controlled H g a.s a.ρ a.K)
    (b : Errors H a.ω g a.s a.e) (hr : RealOn H g a.s a.ρ) (r : g.real) :
    (correct H a.ω g).real := by
  have ps : 0 < a.s := a.scale.pos
  have J := c.smooth.jac_real ps r
  have P := c.smooth.mom_real ps r
  have F (x y : ℝ) :
      (H (atLift g (x,y))).im = 0 ∧ (part H (atLift g (x,y))).im = 0 ∧
      (part (part H) (atLift g (x,y))).im = 0 := by
    have m : ((x:ℂ),(y:ℂ)) ∈ strip a.s := by simp [strip,ps]
    have d := c.disc _ m
    have u := real_part (fun _ q => d.diff q) (hr _ m)
    have v := real_part (fun _ q => d.part_diff q) u
    have q := mem_ball_self (x := atLift g (x,y)) a.positive
    exact ⟨hr _ m _ q rfl (r.1 x y) (P x y),u _ q rfl (r.1 x y) (P x y),
      v _ q rfl (r.1 x y) (P x y)⟩
  have reg := a.regular c b
  apply Labels.advance_real (p := a.scale) (f := terms H g a.ω)
    (j := jets H g a.ω) r reg _ _ _ J P
  · intro x y
    have xu : (fderiv ℂ g.X (x,y) (0,1)).im = 0 :=
      (Labels.derivatives_real ps c.smooth r (x,y)).2.1
    have wu : (fderiv ℂ g.W (x,y) (0,1)).im = 0 :=
      (Labels.derivatives_real ps c.smooth r (x,y)).2.2.2.1
    change (fderiv ℂ g.W (x,y) (0,1) - g.mom (x,y)*fderiv ℂ g.X (x,y) (0,1) +
      H (atLift g (x,y))).im = 0
    simp [Complex.mul_im,xu,wu,P x y,(F x y).1]
  · intro x y
    have xu : (fderiv ℂ g.X (x,y) (0,1)).im = 0 :=
      (Labels.derivatives_real ps c.smooth r (x,y)).2.1
    change ((part H (atLift g (x,y)) - (fderiv ℂ g.X (x,y) (0,1) +
      (a.ω:ℂ)*g.jac (x,y))) / g.jac (x,y)).im = 0
    simp [Complex.div_im,Complex.mul_im,xu,J x y,(F x y).2.1]
  · intro x y
    change (part (part H) (atLift g (x,y)) / (g.jac (x,y))^2).im = 0
    simp [Complex.div_im,Complex.mul_im,J x y,(F x y).2.2,pow_two]

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
