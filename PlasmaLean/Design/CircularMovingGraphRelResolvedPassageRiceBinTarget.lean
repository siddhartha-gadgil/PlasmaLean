/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceBinAbsent
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceBinBound

/-! # Localizing the contact detector to any closed time bin -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Rel.Mild Mild.Pulse.Spatial Cuts
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open scoped Classical Interval
open Bath.Burn.Retain

namespace Orbit.Magnetic.Passage

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
    {u v : Jet Phase} {z : Book} {g : Phase → ℝ} {h χ : Space → ℝ} {C : ℝ}
open Resolved.Maximal

variable {ℓ M : ℝ} {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ} {A : Set Space}

variable {s Δ : ℝ} {a b : I}

/-- A lower bound for the mass of histories present in a closed
time bin and touching the selected surface there. Entry after the
bin has begun and termination before it ends are both allowed. -/
theorem bin_visitors (d : Cuts.Regular D) (p : Process D y i P) (a : u ∈ tests y i)
    (l : 0 < ℓ) (j : 0 ≤ C) (pd : 0 < Δ) (left : s-Δ ∈ I) (right : s+Δ ∈ I)
    (b : ∀ᵐ z ∂P, Throughout z (fun x => |u.1 x| ≤ C ∧ |u.2.1 x| ≤ C/Δ))
    (c : ContDiff ℝ ∞ h) (o : Only h A U ℓ) (k : Local u A ℓ)
    (q : Stairs ψ κ M) {L : ℝ}
    (w : ∀ᶠ n in atTop, L ≤ ∫ x in {x : Phase | x.1 ∈ Icc (s-Δ) (s+Δ)},
      flow i (gateAt (ψ n) h ℓ) u x ∂occupied D y i 0 10) :
    L ≤ 4*C * P.real (Rice.Wait.seen U ℓ Δ s) := by
  have := p.finite
  let u₀ : I := ⟨s-Δ,left⟩
  let v₀ : I := ⟨s+Δ,right⟩
  have ab : u₀ ≤ v₀ := show s-Δ ≤ s+Δ by linarith
  have len : (v₀:ℝ)-u₀ = 2*Δ := by change s+Δ-(s-Δ) = _; ring
  have r : ContDiff ℝ ∞ (atScale h ℓ) := c.comp (contDiff_id.const_smul _)
  have r₁ (n : ℕ) : ContDiff ℝ ∞ (gateAt (ψ n) h ℓ) := (q.regular n).comp r
  have r₂ (n : ℕ) (x) : gateAt (ψ n) h ℓ x ∈ Icc (0:ℝ) 1 := q.covers n _
  have v (n : ℕ) := Bin.charge_mean d p ab a r.continuous (r₁ n) (r₂ n)
  refine supported_limit (fun n => (v n).1)
    (fun n => Bin.point_bound d p a ab pd len _ (r₁ n) (r₂ n) j b) ?_ ?_
  · filter_upwards [Bin.held p,short p l,ae_all_iff.mpr
      (fun n => Bin.charge_eq d p ab a (atScale h ℓ) (r₁ n) (r₂ n))] with z z₀ z₁ z₂ m
    by_cases f : (Icc (u₀:ℝ) v₀ ∩ live z).Nonempty
    · filter_upwards [Bin.missing ab z₀ z₁ q c.continuous o k f m rfl rfl] with n h
      exact Bin.vanishes ab z₀ (z₂ n) (fun _ => h)
    exact Eventually.of_forall fun n => Bin.vanishes ab z₀ (z₂ n) (fun x => (f x).elim)
  filter_upwards [w] with n t
  exact t.trans_eq (v n).2.symm

end Orbit.Magnetic.Passage
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
