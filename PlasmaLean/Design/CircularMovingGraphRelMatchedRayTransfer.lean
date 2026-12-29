/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayFixed

/-! # Transfers between the interior balls with a uniform bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


variable {ψ φ θ : Space → ℝ} {f : Space → Space} {U W K : Set Space} {r N : ℝ}

theorem Relative.zero (W : Set Space) (θ : Space → ℝ) (r : ℝ) :
    Relative W θ r 0 0 :=
  ⟨0,Solves.zero,fun _ _ => rfl,by simp⟩

theorem Relative.sum {ι : Type} (s : Finset ι) {g : ι → Space → Space} {B : ι → ℝ}
    (e : ∀ i, Relative W θ r (B i) (g i)) :
    Relative W θ r (∑ i ∈ s, B i) (fun z => ∑ i ∈ s, g i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using! Relative.zero W θ r
  | @insert i t h ih => simpa only [Finset.sum_insert h] using (e i).add ih

theorem transfer_entry (o : IsOpen U) (j : IsConnected U) (w : U ⊆ W)
    (a : Anchor ψ) (b : Anchor φ) (s : tsupport ψ ⊆ U) (t : tsupport φ ⊆ U)
    (c : IsCompact K) (n : 0 ≤ N) (i : Entry) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ θ : Space → ℝ, (∀ z, 0 ≤ θ z) → (∀ z ∈ U, θ z = 1) →
      ∀ r ∈ Icc (0:ℝ) 1, ∀ f : Space → Space, Load f → tsupport f ⊆ K →
      (∫ y in K, ‖f y‖) ≤ N*r →
        Relative W θ r B (fun z => coefficient f i • exchange ψ φ (site i.1) (coordVec i.2) z) := by
  obtain ⟨L,p,u⟩ := coefficient_bound c i
  obtain ⟨B,h,l⟩ := (atom_exchange o j a b s t (site i.1) (coordVec i.2)).relative w
    (mul_nonneg p n)
  refine ⟨B,h,?_⟩
  intro θ q m r hr f d e g
  refine l θ q m r hr _ ((u f d e).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left g p

/-- A three-component force in dimension three needs only twelve
fixed interior problems, corresponding to the constant and linear
moments. Their solutions are chosen independently of thickness. -/
theorem transfer (o : IsOpen U) (j : IsConnected U) (w : U ⊆ W)
    (a : Anchor ψ) (b : Anchor φ) (s : tsupport ψ ⊆ U) (t : tsupport φ ⊆ U)
    (c : IsCompact K) (n : 0 ≤ N) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ θ : Space → ℝ, (∀ z, 0 ≤ θ z) → (∀ z ∈ U, θ z = 1) →
      ∀ r ∈ Icc (0:ℝ) 1, ∀ f : Space → Space, Load f → tsupport f ⊆ K →
      (∫ y in K, ‖f y‖) ≤ N*r →
        Relative W θ r B (fun z => deposit ψ f z - deposit φ f z) := by
  choose B p q using transfer_entry o j w a b s t c n
  refine ⟨∑ i, B i,Finset.sum_nonneg (fun i _ => p i),?_⟩
  intro θ l e r hr f h d g
  simp_rw [exchange_sum ψ φ h]
  exact Relative.sum (B:=B) Finset.univ
    (g:=fun i z => coefficient f i • exchange ψ φ (site i.1) (coordVec i.2) z)
    (fun i => q i θ l e r hr f h d g)

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
