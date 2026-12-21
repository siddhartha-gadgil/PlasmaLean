/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularReducedStep
public import PlasmaLean.Design.CircularNewtonFrame

/-! # Reconstructing the correction in physical angle and action coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

variable {τ s r Ω μ c : ℝ} {E : Plane → Plane} {X W : ℝ → Plane}

def multiplier (τ s Ω : ℝ) (E : Plane → Plane) (X W : ℝ → Plane) (x : ℝ) :=
  normalFactor s (W (x+Ω)) (twistColumn τ (fderiv ℝ E (X x)))

def normalRhs (τ s Ω c : ℝ) (E : Plane → Plane) (X W : ℝ → Plane) (g : ℝ → ℝ) (x : ℝ) :=
  let d := defect τ s Ω c E X x
  (d.2 - slope (W (x+Ω))*d.1) / (s^2*g (x+Ω))

def angleRhs (τ s Ω c : ℝ) (E : Plane → Plane) (X W : ℝ → Plane) (x : ℝ) :=
  (defect τ s Ω c E X x).1 / (s^2*(W (x+Ω)).1)

def shear (τ Ω : ℝ) (E : Plane → Plane) (X W : ℝ → Plane) (g : ℝ → ℝ) (x : ℝ) :=
  (twistColumn τ (fderiv ℝ E (X x))).1 * g x / (W (x+Ω)).1

theorem ReducedStep.frame {ξ η g : ℝ → ℝ} {b : ℝ}
    (sol : ReducedStep s Ω μ (normalRhs τ s Ω c E X W g)
      (fun x => (g (x+Ω))⁻¹) (angleRhs τ s Ω c E X W) (shear τ Ω E X W g) ξ η b)
    (hs : s ≠ 0) (hw : ∀ t, (W (t+Ω)).1 ≠ 0) (hg : ∀ t, 0 < g t)
    (eq : ∀ t, multiplier τ s Ω E X W t * g t = g (t+Ω) * μ) :
    FrameStep τ s Ω c E X W ξ (fun x => g x * η x) b := by
  refine ⟨hw,?_,?_⟩
  · intro t
    dsimp only
    rw [sol.2]
    unfold angleRhs shear
    have hn := hw t
    field_simp
  · intro t
    change g (t+Ω)*η (t+Ω) - multiplier τ s Ω E X W t * (g t*η t) = _
    rw [← mul_assoc,eq,mul_assoc,← mul_sub,sol.1]
    unfold normalRhs
    have hn := (hg (t+Ω)).ne'
    field_simp

/-- Conditions on Fourier coefficients after the gauge transformation.
The mean equations include the response to the unknown constant translation. -/
def FrameData (τ s Ω μ c : ℝ) (E : Plane → Plane) (X W : ℝ → Plane) (g : ℝ → ℝ) : Prop :=
  let B := normalRhs τ s Ω c E X W g
  let P := fun x => (g (x+Ω))⁻¹
  let C := shear τ Ω E X W g
  let D := angleRhs τ s Ω c E X W
  ∃ B₀ P₀ C₀, FourierData τ B B₀ ∧ FourierData τ P P₀ ∧ FourierData τ C C₀ ∧
    3/4 ≤ P₀ ∧ |C₀-τ| ≤ |τ|/4 ∧
    ∀ w z, Centered s Ω μ B₀ B w → Centered s Ω μ P₀ P z →
      ∃ D₀ Z₀, FourierData τ (fun x => D x + C x*w x) D₀ ∧
        FourierData τ (fun x => C x*z x) Z₀ ∧ |(1-μ)/s^2*Z₀| ≤ |τ|/4

theorem solve_frame (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0)
    (hw : ∀ t, (W (t+shift τ s r)).1 ≠ 0)
    (ha : ∀ t, 0 < multiplier τ s (shift τ s r) E X W t)
    {m : ℝ} (logdata : FourierData τ
      (fun t => Real.log (multiplier τ s (shift τ s r) E X W t) / s^2) m)
    (hm : 1/4 ≤ Real.exp (s^2*m))
    (data : ∀ g : ℝ → ℝ, Continuous g → Function.Periodic g (2*π) → (∀ t, 0 < g t) → g 0 = 1 →
      (∀ t, multiplier τ s (shift τ s r) E X W t * g t = g (t+shift τ s r) * Real.exp (s^2*m)) →
      FrameData τ s (shift τ s r) (Real.exp (s^2*m)) c E X W g) :
    ∃ (ξ h : ℝ → ℝ) (b : ℝ), Continuous ξ ∧ Continuous h ∧
      Function.Periodic ξ (2*π) ∧ Function.Periodic h (2*π) ∧
      FrameStep τ s (shift τ s r) c E X W ξ h b := by
  obtain ⟨G,cG,pG,hG,eqG⟩ := logdata.gauge hf ht hs ha
  let g := fun t => G t / G 0
  have cg : Continuous g := cG.div_const _
  have pg : Function.Periodic g (2*π) := fun t => congrArg (· / G 0) (pG t)
  have hg : ∀ t, 0 < g t := fun t => div_pos (hG _) (hG _)
  have eq (t) : multiplier τ s (shift τ s r) E X W t * g t =
      g (t+shift τ s r) * Real.exp (s^2*m) := by
    unfold g
    rw [← mul_div_assoc,eqG,div_mul_eq_mul_div]
  obtain ⟨_,_,_,fb,fp,fc,hp,hc,next⟩ := data g cg pg hg (div_self (hG 0).ne') eq
  obtain ⟨ξ,η,b,cx,cy,px,py,sol⟩ := solve_reduced hf ht hs hm fb fp fc hp hc next
  exact ⟨ξ,_,b,cx,cg.mul cy,px,pg.mul py,sol.frame hs hw hg eq⟩

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
