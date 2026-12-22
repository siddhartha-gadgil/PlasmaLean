/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallThin

/-! # Control of two moving faces with a gap-dependent coupling cost -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

def TestedModes (f : ℤ × ℤ → ℂ) (ω D B A : ℝ) (S : Finset (ℤ × ℤ)) :=
  HasSum (fun k => ‖f k‖^2) D ∧
  ModeTests (fun k => k.1 * f k) B ∧ ModeTests (fun k => k.2 * f k) B ∧
  ‖f (0,0)‖^2 ≤ A ∧ ∀ k ∈ S, ((k.1:ℝ)*ω+k.2)^2*‖f k‖^2 ≤ A

def halfCost (f : ℤ × ℤ → ℂ) := ∑' k, halfWeight k * ‖f k‖^2

theorem paired_modes {ω C ε : ℝ} (irr : Irrational ω) (pc : 0 < C) (pe : 0 < ε) :
    ∃ (S : Finset (ℤ × ℤ)) (η : ℝ), 0 < η ∧
    ∀ ν L M : ℝ, Irrational ν → 0 < L → 0 ≤ M →
    ∃ (T : Finset (ℤ × ℤ)) (δ K : ℝ), 0 < δ ∧ 0 < K ∧
    ∀ (f g : ℤ × ℤ → ℂ) (E D F : ℝ), 0 ≤ E →
    TestedModes g ν F (L*(E+F)) (δ*E) T →
    TestedModes f ω D (C*(E+M*F+D)) (η*(E+M*F)) S →
    D+F ≤ ε*E ∧ halfCost f + halfCost g ≤ K*E := by
  let a := ε/4
  have pa : 0 < a := by unfold a; positivity
  obtain ⟨S,η,pη,inner⟩ := thin_modes irr pc pa
  refine ⟨S,η,pη,?_⟩
  intro ν L M iv pl pm
  let b := min a (1/(1+M))
  have pb : 0 < b := by unfold b; positivity
  obtain ⟨T,δ,pδ,outer⟩ := thin_modes iv pl pb
  let A := a+2*C*(1+a)
  let B := b+2*L*(1+b)
  have pA : 0 < A := by unfold A; positivity
  have pB : 0 < B := by unfold B; positivity
  refine ⟨T,δ,2*A+B,pδ,by positivity,?_⟩
  rintro f g E D F he ⟨dg,xg,yg,mg,lg⟩ ⟨df,xf,yf,mf,lf⟩
  obtain ⟨small,_,hg⟩ := outer g E F he dg xg yg mg lg
  have pf : 0 ≤ F := dg.tsum_eq ▸ tsum_nonneg (fun k => sq_nonneg ‖g k‖)
  have le : E+M*F ≤ 2*E := by
    have q : b*(1+M) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [mul_le_mul_of_nonneg_right q he,mul_le_mul_of_nonneg_left small pm]
  obtain ⟨tiny,_,hf⟩ := inner f (E+M*F) D (by positivity) df xf yf mf lf
  constructor
  · have h := mul_le_mul_of_nonneg_right (show b ≤ a from min_le_left _ _) he
    have i := mul_le_mul_of_nonneg_left le pa.le
    unfold a at h i tiny
    linarith
  · have k : halfCost f ≤ A*(2*E) := hf.trans (mul_le_mul_of_nonneg_left le pA.le)
    have l : halfCost g ≤ B*E := hg
    linarith

end Persist

end PlasmaLean.Circular.Construction.Flow
