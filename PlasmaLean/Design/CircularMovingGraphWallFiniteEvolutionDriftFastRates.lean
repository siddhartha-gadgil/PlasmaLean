/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftFastState

/-! # A simultaneous lower bound for both rates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

namespace Drift
open Interior

variable {Ω D E : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B : Space → Space} {x : Space}
    {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space}

variable {φ : Space → ℝ} {c : Space} {T : ℝ}

variable {h β : ℝ}

variable {b M R : ℝ}

def Fast (P : ℝ → Space ≃ₜ Space) (B : Space → Space) (Ω : Set Space) (T M : ℝ) : Prop :=
  ∃ x y : Space, ∃ r > (0:ℝ), ball x r ⊆ Ω ∧ ball y r ⊆ Ω ∧
    Disjoint (ball x r) (ball y r) ∧
    ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, s < t →
      (∀ z ∈ ball x r, M*(t-s) < density (P t) (P t z) - density (P s) (P s z)) ∧
      (∀ z ∈ ball y r, M*(t-s) < density (P s) (P s z) - density (P t) (P t z)) ∧
      ∀ z ∈ ball x r ∪ ball y r,
        M*(t-s) < ‖pushField (P t) B (P t z) - pushField (P s) B (P s z)‖

theorem CoupledChanges.fast (a : CoupledChanges P B b β T Ω)
    (m : 0 < M) (d : M ≤ b/2) (f : M ≤ b*β/4) (k : R ≤ T) : Fast P B Ω R M := by
  have q : 0 < b := by linarith only [m,d]
  obtain ⟨x,y,r,p,h,j,e,v,w⟩ := a
  have i := Icc_subset_Icc_right (b := 0) k
  refine ⟨x,y,r,p,h,j,e,?_⟩
  intro t ht s hs st
  have l := mul_le_mul_of_nonneg_right d (sub_nonneg.mpr st.le)
  refine ⟨fun _ hz => l.trans_lt (v.increase q (i ht) (i hs) st hz),
    fun _ hz => l.trans_lt (w.decrease q (i ht) (i hs) st hz),?_⟩
  intro z hz
  rw [mul_comm]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left f (sub_nonneg.mpr st.le)) ?_
  rcases hz with hx | hy
  · simpa only [abs_of_pos q] using (v _ (i ht) _ (i hs) st z hx).2
  simpa only [abs_neg,abs_of_pos q] using (w _ (i ht) _ (i hs) st z hy).2

theorem choose_width (p : 0 < β) (m : 0 < M) {a : ℝ} (l : 0 < a) :
    ∃ R > (0:ℝ), ∀ h ∈ Ioc 0 R, ∀ c : Space, a ≤ ‖c‖ →
      M ≤ (‖c‖/h)/2 ∧ M ≤ (‖c‖/h)*β/4 := by
  let k := max (M*2) (M*4/β)
  have j : 0 < k := lt_max_of_lt_left (by positivity)
  refine ⟨a/k,div_pos l j,?_⟩
  intro h ph c n
  have e : k ≤ ‖c‖/h := by
    rw [le_div_iff₀ ph.1,mul_comm]
    exact ((le_div_iff₀ j).mp ph.2).trans n
  rw [show M ≤ ‖c‖/h/2 ↔ _ from le_div_iff₀ (by norm_num : (0:ℝ)<2),
    show M ≤ ‖c‖/h*β/4 ↔ _ from le_div_iff₀ (by norm_num : (0:ℝ)<4)]
  exact ⟨(le_max_left _ _).trans e,(div_le_iff₀ p).mp ((le_max_right _ _).trans e)⟩

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
