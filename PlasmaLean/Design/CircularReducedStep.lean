/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGauge
public import PlasmaLean.Theory.Circular.MeanSystem

/-! # Solving the triangular correction equations including both means -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

variable {τ s r μ : ℝ}

def Centered (s Ω μ m : ℝ) (f v : ℝ → ℝ) : Prop :=
  Continuous v ∧ Function.Periodic v (2*π) ∧
    ∀ x, v (x+Ω) - μ*v x = s^2*(f x - m)

def ReducedStep (s Ω μ : ℝ) (B P D C ξ η : ℝ → ℝ) (b : ℝ) : Prop :=
  (∀ x, η (x+Ω) - μ*η x = s^2*(B x - P x*b)) ∧
  ∀ x, ξ (x+Ω) - ξ x = s^2*(D x + C x*η x)

/-- No division by 1−μ. The vertical offset and mean normal correction
solve a two by two system which remains invertible even at μ = 1. -/
theorem solve_reduced_of_det (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0)
    {B P D C : ℝ → ℝ} {B₀ P₀ C₀ : ℝ}
    (hμ : 1/4 ≤ μ) (fb : FourierData τ B B₀) (fp : FourierData τ P P₀)
    (fc : FourierData τ C C₀)
    (next : ∀ w z, Centered s (shift τ s r) μ B₀ B w →
      Centered s (shift τ s r) μ P₀ P z →
      ∃ D₀ Z₀, FourierData τ (fun x => D x + C x*w x) D₀ ∧
        FourierData τ (fun x => C x*z x) Z₀ ∧ P₀*C₀+(1-μ)/s^2*Z₀ ≠ 0) :
    ∃ (ξ η : ℝ → ℝ) (b : ℝ), Continuous ξ ∧ Continuous η ∧
      Function.Periodic ξ (2*π) ∧ Function.Periodic η (2*π) ∧
      ReducedStep s (shift τ s r) μ B P D C ξ η b := by
  obtain ⟨w,cw,pw,ew⟩ := fb.solve hf ht hs hμ
  obtain ⟨z,cz,pz,ez⟩ := fp.solve hf ht hs hμ
  obtain ⟨D₀,Z₀,fd,fz,hz⟩ := next w z ⟨cw,pw,ew⟩ ⟨cz,pz,ez⟩
  have ne := hz
  obtain ⟨b,t,me,ma,_⟩ := mean_system (B := B₀) (D := D₀) ne
  have one : (1:ℝ)/4 ≤ 1 := by norm_num
  obtain ⟨i,ci,pi',ei⟩ := fd.solve hf ht hs one
  obtain ⟨j,cj,pj,ej⟩ := fz.solve hf ht hs one
  obtain ⟨k,ck,pk,ek⟩ := fc.solve hf ht hs one
  refine ⟨fun x => i x - b*j x + t*k x,fun x => w x - b*z x + t,b,
    by fun_prop,by fun_prop,?_,?_,?_,?_⟩
  · intro x; dsimp only; rw [pi' x,pj x,pk x]
  · intro x; dsimp only; rw [pw x,pz x]
  · intro x
    have mean : s^2*P₀*b + (1-μ)*t = s^2*B₀ := by
      field_simp at me
      linarith
    linear_combination ew x - b * ez x + mean
  · intro x
    dsimp only
    linear_combination ei x - b * ej x + t * ek x - s^2 * ma

theorem solve_reduced (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0)
    {B P D C : ℝ → ℝ} {B₀ P₀ C₀ : ℝ}
    (hμ : 1/4 ≤ μ) (fb : FourierData τ B B₀) (fp : FourierData τ P P₀)
    (fc : FourierData τ C C₀) (hp : 3/4 ≤ P₀) (hc : |C₀-τ| ≤ |τ|/4)
    (next : ∀ w z, Centered s (shift τ s r) μ B₀ B w →
      Centered s (shift τ s r) μ P₀ P z →
      ∃ D₀ Z₀, FourierData τ (fun x => D x + C x*w x) D₀ ∧
        FourierData τ (fun x => C x*z x) Z₀ ∧ |(1-μ)/s^2*Z₀| ≤ |τ|/4) :
    ∃ (ξ η : ℝ → ℝ) (b : ℝ), Continuous ξ ∧ Continuous η ∧
      Function.Periodic ξ (2*π) ∧ Function.Periodic η (2*π) ∧
      ReducedStep s (shift τ s r) μ B P D C ξ η b := by
  apply solve_reduced_of_det hf ht hs hμ fb fp fc
  intro w z hw hz
  obtain ⟨d,y,fd,fy,b⟩ := next w z hw hz
  exact ⟨d,y,fd,fy,abs_pos.mp (lt_of_lt_of_le (by positivity) (mean_det_bound hp hc b))⟩

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
