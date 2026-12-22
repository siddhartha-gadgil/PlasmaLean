/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFlowDouble

/-! # Uniform charts for finite travel times -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PlasmaLean.Circular.Construction.Flow.Cauchy




open Travel




theorem finite_flow {r M C : ℝ} (pr : 0 < r) (pm : 0 < M) (pc : 0 < C) (T : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {V : Space → Space} {y : ℝ → Plane} {a b : ℝ},
      |b-a| ≤ T → ControlledLeg V C y a b →
      (∀ t ∈ uIcc a b, ShortFlow V (t,y t) r M) → FlowLeg V C y a b ρ (2*M) := by
  have ps : 0 < legSize r C := by unfold legSize; positivity
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (T/legSize r C) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ ps] at hn
  suffices ∀ k : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ {V : Space → Space} {y : ℝ → Plane} {a b : ℝ},
      |b-a| < 2^k * legSize r C → ControlledLeg V C y a b →
      (∀ t ∈ uIcc a b, ShortFlow V (t,y t) r M) → FlowLeg V C y a b ρ (2*M) by
    obtain ⟨ρ,pρ,k⟩ := this n
    exact ⟨ρ,pρ,fun {_ _ _ _} le => k (le.trans_lt hn)⟩
  intro k
  induction k with
  | zero =>
    refine ⟨legSize r C,ps,?_⟩
    intro V y a b le sol h
    exact short_leg pc pr (h _ left_mem_uIcc) sol (by simpa using le)
  | succ k ih =>
    obtain ⟨ρ,pρ,h⟩ := ih
    refine ⟨safeRadius ρ (2*M) ρ,safeRadius_pos pρ (by positivity) pρ,?_⟩
    intro V y a b le sol s
    have mid : (a+b)/2 ∈ uIcc a b := by
      rcases le_total a b with e|e
      · rw [uIcc_of_le e]; exact ⟨by linarith,by linarith⟩
      · rw [uIcc_of_ge e]; exact ⟨by linarith,by linarith⟩
    have l := uIcc_subset_uIcc left_mem_uIcc mid
    have u := uIcc_subset_uIcc mid right_mem_uIcc
    rw [pow_succ] at le
    have half : |(b-a)/2| < 2^k*legSize r C := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
    refine double_leg pρ (by positivity) sol
      (h ?_ (fun t ht => sol t (l ht)) (fun t ht => s t (l ht)))
      (h ?_ (fun t ht => sol t (u ht)) (fun t ht => s t (u ht)))
    · rwa [show (a+b)/2-a = (b-a)/2 by ring]
    · rwa [show b-(a+b)/2 = (b-a)/2 by ring]

end Persist
end PlasmaLean.Circular.Construction.Flow
