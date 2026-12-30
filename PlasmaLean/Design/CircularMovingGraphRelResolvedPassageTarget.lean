/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageFront

/-! # Only histories reaching the marked surface can contribute in the limit -/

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

def gateAt (ψ : ℝ → ℝ) (h : Space → ℝ) (ℓ : ℝ) :=
  ψ ∘ atScale h ℓ

def Local (u : Jet Phase) (A : Set Space) (ℓ : ℝ) :=
  ∀ s : Phase, ℓ⁻¹ • s.2.1 ∉ A → u.1 s = 0 ∧ u.2.1 s = 0

def Only (h : Space → ℝ) (A U : Set Space) (ℓ : ℝ) :=
  ∀ x ∈ cthickening (SI.light * 10 / ℓ) A, h x = 0 → x ∈ U

theorem missing (s : Short ℓ z) (p : Stairs ψ κ M) (a : Continuous h)
    (o : Only h A U ℓ) (k : Local u A ℓ) (b : z ∉ reaching U ℓ) :
    ∀ᶠ n in atTop, Throughout z (EqualAt (gateAt (ψ n) h ℓ) (atScale h ℓ) u z) := by
  by_cases q : ∃ t ∈ live z, trace ℓ z t ∈ A
  · obtain ⟨t,m,w⟩ := q
    have j (r : ℝ) (d : r ∈ live z) : h (trace ℓ z r) ≠ 0 := by
      intro e
      have f := mem_cthickening_of_dist_le _ _ _ A w (s.distance _ d _ m)
      exact b ⟨r,d,o _ f e⟩
    filter_upwards [same_side s p a j] with n g
    exact s.throughout (fun r d => Or.inl (sub_eq_zero.mpr (g r d)))
  exact Eventually.of_forall fun _ =>
    s.throughout (fun t m => Or.inr (k _ (fun i => q ⟨t,m,i⟩)))

theorem visitors (d : Cuts.Regular D) (p : Process D y i P) (a : u ∈ tests y i)
    (l : 0 < ℓ) (j : 0 ≤ C) (b : ∀ᵐ z ∂P, Throughout z (BoundedAt u C))
    (c : ContDiff ℝ ∞ h) (o : Only h A U ℓ) (k : Local u A ℓ)
    (q : Stairs ψ κ M) {L : ℝ}
    (w : ∀ᶠ n in atTop, L ≤ ∫ s, flow i (gateAt (ψ n) h ℓ) u s ∂occupied D y i 0 10) :
    L ≤ 12*C * P.real (reaching U ℓ) := by
  have r : ContDiff ℝ ∞ (atScale h ℓ) := c.comp (contDiff_id.const_smul _)
  refine demand d p a r.continuous j b (fun n => (q.regular n).comp r)
    (fun n x => q.covers n _) ?_ w
  filter_upwards [short p l] with z s
  exact missing s q c.continuous o k

end Orbit.Magnetic.Passage
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
