/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortPaired

/-! # Resolving the endpoint of a delay window by one-sided grids -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}

namespace Delay
variable {n j : ℕ}

def signAt (A : Set Space) (σ : ℝ) (n j : ℕ) (z : Kinetic.Book) : Prop :=
  side A z (Kinetic.instant (tick n j)) - side A z (Kinetic.instant (tick n (j+1))) = σ

def follows (A : Set Space) (σ Δ : ℝ) (n j : ℕ) (z : Kinetic.Book) : Prop :=
  ∃ k ∈ Finset.range (10*(n+1)), signAt A (-σ) n k z ∧
    Kinetic.instant (tick n j) < Kinetic.instant (tick n k) ∧
    Kinetic.instant (tick n k) ≤ Kinetic.instant (tick n (j+1)) + Δ

def grid (A : Set Space) (σ Δ : ℝ) (n : ℕ) (z : Kinetic.Book) :=
  (Finset.range (10*(n+1))).filter fun j => signAt A σ n j z ∧ follows A σ Δ n j z

theorem recognize (h : Good A i z) :
    ∀ᶠ n in atTop, ∀ σ : ℝ, |σ| = 1 → ∀ j < 10*(n+1),
      signAt A σ n j z ↔ ∃ t ∈ times A σ z, bin n t = j := by
  have c : ∀ᶠ n in atTop, ∀ t ∈ hits A z,
      side A z (prior n t) - side A z (after n t) = orientation A z t :=
    h.finite.eventually_all.mpr fun _ a => h.recognize a
  filter_upwards [c] with n u
  intro σ a j w
  constructor
  · intro m
    by_cases k : j ∈ h.finite.toFinset.image (bin n)
    · obtain ⟨t,b,rfl⟩ := Finset.mem_image.mp k
      have e := h.finite.mem_toFinset.mp b
      exact ⟨t,h.mem_times.mpr ⟨e,(u t e).symm.trans m⟩,rfl⟩
    rw [signAt,h.empty_cell n j w k,sub_self] at m
    simp [← m] at a
  rintro ⟨t,b,rfl⟩
  exact (u t (h.mem_times.mp b).1).trans (h.mem_times.mp b).2

theorem resolve (h : Good A i z) {s : ℝ} (a : t ∈ hits A z) (b : s ∈ hits A z) (Δ : ℝ) :
    ∀ᶠ n in atTop, (prior n t < prior n s ∧ prior n s ≤ after n t + Δ) ↔
      t < s ∧ s ≤ t + Δ := by
  have l := (tendsto_nhdsWithin_iff.mp (prior_limit a.1)).1
  have r := (tendsto_nhdsWithin_iff.mp (prior_limit b.1)).1
  have k := (tendsto_nhdsWithin_iff.mp (h.after_limit a)).1
  rcases lt_trichotomy t s with u|u|u
  · rcases le_or_gt s (t+Δ) with m|m
    · filter_upwards [l.eventually_lt r u] with n e
      exact iff_of_true ⟨e,(h.between b n).1.le.trans
        (m.trans (add_le_add (h.between a n).2.le le_rfl))⟩ ⟨u,m⟩
    filter_upwards [(k.add_const Δ).eventually_lt r m] with n e
    exact iff_of_false (fun y => e.not_ge y.2) (fun y => m.not_ge y.2)
  · subst s
    simp
  filter_upwards [r.eventually_lt l u] with n e
  exact iff_of_false (fun y => e.not_gt y.1) (fun y => u.not_gt y.1)

end Delay
end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
