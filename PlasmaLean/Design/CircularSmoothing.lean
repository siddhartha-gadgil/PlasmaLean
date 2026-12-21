/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularNewtonEstimate

/-! # Smoothing a circle correction without dividing the smoothing error by the twist -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

/-- Signed kernels are allowed so the filter may reproduce low modes. -/
structure Kernel where
  k : ℝ → ℝ
  cont : Continuous k
  mass : (∫ u in (0:ℝ)..2*π, k u) = 1

def Kernel.apply (S : Kernel) (f : ℝ → Plane) (x : ℝ) : Plane :=
  ∫ u in (0:ℝ)..2*π, S.k u • f (x+u)

theorem Kernel.const (S : Kernel) (p : Plane) (x : ℝ) :
    S.apply (fun _ => p) x = p := by
  rw [Kernel.apply,intervalIntegral.integral_smul_const,S.mass,one_smul]

theorem Kernel.smul (S : Kernel) (f : ℝ → Plane) (a x : ℝ) :
    S.apply (fun t => a • f t) x = a • S.apply f x := by
  simp only [Kernel.apply,← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro u _
  exact smul_comm _ _ _

theorem Kernel.add (S : Kernel) {f g : ℝ → Plane} (cf : Continuous f) (cg : Continuous g)
    (x : ℝ) : S.apply (fun t => f t + g t) x = S.apply f x + S.apply g x := by
  have c (a : ℝ → Plane) (ca : Continuous a) :
      Continuous (fun u => S.k u • a (x+u)) := S.cont.smul (by fun_prop)
  simp only [Kernel.apply,smul_add]
  exact intervalIntegral.integral_add ((c f cf).intervalIntegrable ..)
    ((c g cg).intervalIntegrable ..)

theorem Kernel.shifted (S : Kernel) (f : ℝ → Plane) (x Ω : ℝ) :
    S.apply (fun t => f (t+Ω)) x = S.apply f (x+Ω) := by
  unfold Kernel.apply
  simp only [add_right_comm x _ Ω]

def linearPart (τ : ℝ) (E : Plane → Plane) (X v : ℝ → Plane) (t : ℝ) : Plane :=
  (τ * (v t).2,0) + fderiv ℝ E (X t) (v t)

def remainder (E : Plane → Plane) (X v : ℝ → Plane) (t : ℝ) : Plane :=
  E (X t+v t) - E (X t) - fderiv ℝ E (X t) (v t)

variable {τ s Ω c b : ℝ} {E : Plane → Plane} {X W v : ℝ → Plane} {ξ h : ℝ → ℝ}

theorem change_defect (t : ℝ) :
    defect τ s Ω (c+b) E (X+v) t = defect τ s Ω c E X t + v t - v (t+Ω) +
      s^2 • (linearPart τ E X v t + remainder E X v t) - (s^2*b) • up := by
  ext <;> simp [defect,twistStep,linearPart,remainder,up] <;> ring

private theorem filtered (S : Kernel) {R L J : ℝ → Plane}
    (cv : Continuous v) (cr : Continuous R) (cl : Continuous L) (cj : Continuous J)
    (eq : ∀ t, v t + (R t + s^2 • L t) = v (t+Ω) + (J t + (s^2*b) • up))
    (x : ℝ) :
    S.apply v x + (S.apply R x + s^2 • S.apply L x) =
    S.apply v (x+Ω) + (S.apply J x + (s^2*b) • up) := by
  have a := congrArg (fun f => S.apply f x) (funext eq)
  change S.apply (fun t => v t + (R t + s^2 • L t)) x =
    S.apply (fun t => v (t+Ω) + (J t + (s^2*b) • up)) x at a
  have cs : Continuous (fun t => v (t+Ω)) := by fun_prop
  rw [S.add (g := fun t => R t + s^2 • L t) cv (by fun_prop),
    S.add (g := fun t => s^2 • L t) cr (by fun_prop),
    S.smul,S.add (g := fun t => J t + (s^2*b) • up) cs (by fun_prop),S.add cj continuous_const,S.const,S.shifted] at a
  exact a

def tangentError (R : ℝ → Plane) (ξ : ℝ → ℝ) (t : ℝ) := ξ t • deriv R t

/-- The part of the linearized operator which fails to commute with
averaging already carries the factor s². -/
theorem FrameStep.smoothed (step : FrameStep τ s Ω c E X W ξ h b)
    (dx : ∀ t, HasDerivAt X (W t) t) (de : ∀ t, DifferentiableAt ℝ E (X t))
    (cv : Continuous (correction W ξ h))
    (cl : Continuous (linearPart τ E X (correction W ξ h)))
    (cj : Continuous (tangentError (defect τ s Ω c E X) ξ))
    (S : Kernel) (t : ℝ) :
    let R := defect τ s Ω c E X
    let v := correction W ξ h
    defect τ s Ω (c+b) E (X + S.apply v) t =
      R t - S.apply R t + S.apply (tangentError R ξ) t +
      s^2 • (linearPart τ E X (S.apply v) t - S.apply (linearPart τ E X v) t +
        remainder E X (S.apply v) t) := by
  let R := defect τ s Ω c E X
  let v := correction W ξ h
  have cr : Continuous R := continuous_iff_continuousAt.mpr fun x =>
    (tangent_identity (τ := τ) (s := s) (c := c) (dx x) (dx _) (de x)).continuousAt
  have eq (x : ℝ) : v x + (R x + s^2 • linearPart τ E X v x) =
      v (x+Ω) + (tangentError R ξ x + (s^2*b) • up) := by
    have e := step.error (dx x) (dx _) (de x)
    change defect τ s Ω (c+b) E (X+v) x = tangentError R ξ x + s^2 • remainder E X v x at e
    rw [change_defect,smul_add] at e
    unfold R at *
    linear_combination (norm := abel) e
  have f := filtered S cv cr cl cj eq t
  dsimp only
  rw [change_defect,smul_add,smul_add,smul_sub]
  change S.apply v t + (S.apply R t + s^2 • S.apply (linearPart τ E X v) t) =
    S.apply v (t+Ω) + (S.apply (tangentError R ξ) t + (s^2*b) • up) at f
  unfold R v at f
  linear_combination (norm := abel) f

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
