/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingConeProduct

/-! # Fractional orbit regularity via local bounds at the interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth





open scoped fwdDiff


variable {U O S : Set Space} {M : ℝ → ShapeCoefficient} {a b n : ℕ}



/-- The low-order translated increments on a set of interfaces. -/
def CollarJet (P : AmbientShift) (U S : Set Space) (v : gradientSpace U) (b : ℕ) :=
  ∀ a : ℕ, CollarRate U S (fun j =>
    Δ_[dyStep j] ^[b] (fun t => P.pullGradient U t v) (a • dyStep j)) b

theorem CollarJet.union {P : AmbientShift} {T : Set Space} {v : gradientSpace U}
    (first : CollarJet P U S v b) (second : CollarJet P U T v b) :
    CollarJet P U (S ∪ T) v b := by
  intro a
  obtain ⟨O,o,s,C,c,u⟩ := first a
  obtain ⟨V,p,t,D,d,w⟩ := second a
  refine ⟨O ∪ V,o.union p,union_subset_union s t,C+D,add_nonneg c d,?_⟩
  filter_upwards [u,w] with j uj wj
  have q := pow_pos (dyStep_pos j) b
  filter_upwards [uj,wj] with y h g m
  rw [add_mul]
  exact m.elim (fun x => (h x).trans (le_add_of_nonneg_right (by positivity)))
    (fun x => (g x).trans (le_add_of_nonneg_left (by positivity)))

variable (P : AmbientShift) (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
    (v : gradientSpace U)

include mu inv

theorem CollarJet.of_window {K : Set Space} (cp : IsCompact K) (cs : IsCompact S)
    (inside : S ⊆ interior K) (side : ∀ x ∈ S, Cone.Side U x)
    (c : ContDiffAt ℝ b (fun t => P.pullGradient U t v) 0)
    (jet : VectorH (U ∩ K) 2 (iteratedDeriv b (fun t => P.pullGradient U t v) 0)) :
    CollarJet P U S v b := by
  obtain ⟨O,o,s,C,p,h⟩ := P.collar_stencil mu inv cp cs inside side c jet
  exact fun a => ⟨O,o,s,C,p,h a⟩

/-- Split the integer orders at q. Lower metric differences act in
operator norm. Higher ones need only their volume mass and the first
n−q field increments near the interfaces. -/
theorem collar_half {q : ℕ} (hq : q ≤ n)
    {K : ℝ} (inverse : ∀ x, ‖x‖ ≤ K * ‖compress U M 0 x‖)
    (load : ∀ m ≤ n, AtOrder m (fun t => compress U M t (P.pullGradient U t v)))
    (endLoad : HalfOrbit n (fun t => compress U M t (P.pullGradient U t v)))
    (low : ∀ a : ℕ, 0 < a → a ≤ q → AtOrder a (compress U M))
    (collar : ∀ a : ℕ, q < a → a ≤ n+1 → CollarMatrix U S M a)
    (mass : ∀ a : ℕ, q < a → a ≤ n → ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j in atTop,
      matrixMass U (Δ_[dyStep j] ^[a] M 0) ≤ B * (dyStep j^a)^2)
    (top : Summable (fun j => ((2:ℝ)^j)^(2*n+1) * matrixMass U (Δ_[dyStep j] ^[n+1] M 0)))
    (jets : ∀ b ≤ n-q, CollarJet P U S v b) :
    HalfOrbit n (fun t => P.pullGradient U t v) := by
  apply pull_half_recurrence P mu inv v (compress U M) inverse load endLoad
  · intro a b ha le sum h
    rcases le_or_gt a q with hq'|hq'
    · have c := low a ha hq'
      unfold AtOrder at c
      exact c.apply h
    exact (collar a hq' (by omega)).mixed mu h (jets b (by omega) a) (mass a hq' le)
  · have rate := pull_shift_rate P mu inv (v := v) (n+1) 0 (AtOrder.zero _)
    exact (collar (n+1) (by omega) le_rfl).endpoint mu rate (jets 0 (by omega) (n+1)) top

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
