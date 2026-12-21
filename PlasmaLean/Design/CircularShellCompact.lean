/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepConstructionOuter

/-! # Uniform displacement bounds from local estimates on pairs -/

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

def SmallOn (S : Set Space) (K : Plane → Space) (f : Space → Space) (δ : ℝ) :=
  (∀ x ∈ S, ‖f x‖ ≤ δ) ∧ ∀ p q, dist (f (K p)) (f (K q)) ≤ δ * dist p q

def PairBound (S : Set Space) (K : Plane → Space) (κ : ℝ) (U : Set (Space × Space)) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ f, SmallOn S K f δ →
    ∀ q ∈ U, dist (f q.1) (f q.2) ≤ κ * dist q.1 q.2

theorem uniform_pair {S : Set Space} {K : Plane → Space} {κ : ℝ}
    (cp : IsCompact S) (loc : ∀ x ∈ S ×ˢ S, ∃ U ∈ 𝓝[S ×ˢ S] x, PairBound S K κ U) :
    PairBound S K κ (S ×ˢ S) := by
  have mono {f : Space → Space} {δ ε : ℝ} (h : SmallOn S K f δ) (le : δ ≤ ε) :
      SmallOn S K f ε :=
    ⟨fun x hx => (h.1 x hx).trans le,fun p q =>
      (h.2 p q).trans (mul_le_mul_of_nonneg_right le dist_nonneg)⟩
  refine (cp.prod cp).induction_on (p := PairBound S K κ) ?_ ?_ ?_ loc
  · exact ⟨1,one_pos,fun _ _ _ hx => hx.elim⟩
  · rintro s t sub ⟨δ,pd,h⟩
    exact ⟨δ,pd,fun f hf x hx => h f hf x (sub hx)⟩
  · rintro s t ⟨δ,pd,h⟩ ⟨ε,pe,g⟩
    refine ⟨min δ ε,lt_min pd pe,?_⟩
    intro f hf x hx
    exact hx.elim (h f (mono hf (min_le_left _ _)) x) (g f (mono hf (min_le_right _ _)) x)

end Persist

end PlasmaLean.Circular.Construction.Flow
