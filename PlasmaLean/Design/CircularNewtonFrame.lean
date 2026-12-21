/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularConjugacy

/-! # Tangent and vertical corrections to an approximate invariant circle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

def up : Plane := (0,1)

def defect (τ s Ω c : ℝ) (E : Plane → Plane) (X : ℝ → Plane) (t : ℝ) : Plane :=
  twistStep τ s E (X t) - X (t+Ω) - (s^2*c) • up

def correction (W : ℝ → Plane) (ξ h : ℝ → ℝ) (t : ℝ) : Plane :=
  ξ t • W t + h t • up

def twistColumn (τ : ℝ) (L : Plane →L[ℝ] Plane) : Plane := (τ,0) + L up

def slope (W : Plane) : ℝ := W.2 / W.1

def normalFactor (s : ℝ) (w k : Plane) : ℝ := 1 + s^2 * (k.2 - slope w * k.1)

variable {τ s Ω c : ℝ} {E : Plane → Plane} {X W : ℝ → Plane} {t : ℝ}

theorem tangent_identity (dx : HasDerivAt X (W t) t)
    (dy : HasDerivAt X (W (t+Ω)) (t+Ω)) (de : DifferentiableAt ℝ E (X t)) :
    HasDerivAt (defect τ s Ω c E X)
      (W t + s^2 • ((τ * (W t).2, (0:ℝ)) + fderiv ℝ E (X t) (W t)) - W (t+Ω)) t := by
  have dy' : HasDerivAt (fun a => X (a+Ω)) (W (t+Ω)) t := by
    simpa using! dy.scomp t ((hasDerivAt_id' t).add_const Ω)
  have ex := de.hasFDerivAt.comp_hasDerivAt t dx
  let L : Plane →L[ℝ] Plane := (τ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0
  have lin := L.hasFDerivAt.comp_hasDerivAt t dx
  have a := (dx.add_const (omega*(2*π), (0:ℝ))).add ((lin.add ex).const_smul (s^2))
  have eq : defect τ s Ω c E X = fun u =>
      (X u + (omega*(2*π), (0:ℝ)) + s^2 • (L (X u) + E (X u))) -
        X (u+Ω) - (s^2*c) • up := by
    ext <;> simp [defect,twistStep,L,mul_add]
  rw [eq]
  exact (a.sub dy').sub_const _

/-- Triangular equations in the moving frame. The tangent column carries
a derivative of the old defect, which stays in the new error. -/
structure FrameStep (τ s Ω c : ℝ) (E : Plane → Plane) (X W : ℝ → Plane)
    (ξ h : ℝ → ℝ) (b : ℝ) : Prop where
  regular : ∀ t, (W (t+Ω)).1 ≠ 0
  angle : ∀ t, let k := twistColumn τ (fderiv ℝ E (X t))
    (ξ (t+Ω)-ξ t) * (W (t+Ω)).1 =
      (defect τ s Ω c E X t).1 + s^2*k.1*h t
  vertical : ∀ t, let k := twistColumn τ (fderiv ℝ E (X t))
    h (t+Ω) - normalFactor s (W (t+Ω)) k * h t =
      (defect τ s Ω c E X t).2 - slope (W (t+Ω)) * (defect τ s Ω c E X t).1 - s^2*b

private theorem cancel_frame {w k d : Plane} {x y u v b : ℝ} (hw : w.1 ≠ 0)
    (a : (y-x)*w.1 = d.1+s^2*k.1*u)
    (n : v-normalFactor s w k*u = d.2-slope w*d.1-s^2*b) :
    d + (x-y) • w + u • (up + s^2 • k) - v • up - (s^2*b) • up = 0 := by
  have m : slope w * w.1 = w.2 := div_mul_cancel₀ _ hw
  unfold normalFactor at n
  ext <;> simp only [up,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_zero,Prod.snd_zero]
  · linarith
  · linear_combination -n - slope w * a + (y-x) * m

variable {ξ h : ℝ → ℝ} {b : ℝ}

/-- Exact error identity, with the tangent error and the Taylor remainder
as separate terms. -/
theorem FrameStep.error (step : FrameStep τ s Ω c E X W ξ h b)
    (dx : HasDerivAt X (W t) t) (dy : HasDerivAt X (W (t+Ω)) (t+Ω))
    (de : DifferentiableAt ℝ E (X t)) :
    let v := correction W ξ h
    defect τ s Ω (c+b) E (X+v) t = ξ t • deriv (defect τ s Ω c E X) t +
      s^2 • (E (X t+v t) - E (X t) - fderiv ℝ E (X t) (v t)) := by
  have zero := cancel_frame (step.regular t) (step.angle t) (step.vertical t)
  dsimp only
  rw [(tangent_identity (τ := τ) (s := s) (c := c) dx dy de).deriv]
  conv_rhs => rw [← add_zero (_ + _),← zero]
  simp only [defect,twistStep,Pi.add_apply,correction,twistColumn, map_add,map_smul]
  ext <;> simp [up] <;> ring

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
