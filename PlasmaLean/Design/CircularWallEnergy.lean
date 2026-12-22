/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallPair

/-! # A conditional energy bound for coupled Fourier tests at two interfaces -/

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

theorem paired_energy {ω C J : ℝ} (irr : Irrational ω) (pc : 0 < C) (pj : 0 < J) :
    ∃ (S : Finset (ℤ × ℤ)) (η : ℝ), 0 < η ∧
    ∀ ν L M : ℝ, Irrational ν → 0 < L → 0 ≤ M →
    ∃ (T : Finset (ℤ × ℤ)) (δ K : ℝ), 0 < δ ∧ 0 < K ∧
    ∀ (f g : ℤ × ℤ → ℂ) (E D F W P : ℝ), 0 ≤ E → 0 ≤ P →
    TestedModes g ν F (L*(E+F)) (δ*E) T →
    TestedModes f ω D (C*(E+M*F+D)) (η*(E+M*F)) S →
    E + P - J*(D+F) ≤ W →
    E/2 + P ≤ W ∧ halfCost f + halfCost g ≤ K*W := by
  obtain ⟨S,η,pη,go⟩ := paired_modes irr pc (show 0 < 1/(2*J) by positivity)
  refine ⟨S,η,pη,?_⟩
  intro ν L M iv pl pm
  obtain ⟨T,δ,K,pd,pk,h⟩ := go ν L M iv pl pm
  refine ⟨T,δ,2*K,pd,by positivity,?_⟩
  intro f g E D F W P he pp a b lower
  obtain ⟨small,cost⟩ := h f g E D F he a b
  have le := mul_le_mul_of_nonneg_left small pj.le
  rw [← mul_assoc,show J*(1/(2*J)) = 1/2 by field_simp] at le
  have pos : E/2 + P ≤ W := by linarith
  have v := mul_le_mul_of_nonneg_left (show E ≤ 2*W by linarith) pk.le
  exact ⟨pos,cost.trans (by linarith)⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
