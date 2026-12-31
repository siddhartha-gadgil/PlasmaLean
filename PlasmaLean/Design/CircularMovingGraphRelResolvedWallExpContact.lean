/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallExpTest

/-! # Exponential tail for a first visit by any thermal history -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open WallBirth
variable {d l : ℝ} {S : Set Space}


variable {Q E : Measure Book} {K β N : ℝ} {A U : Set Space}

theorem start_exp (b : Cuts.Regular D) (hl : 0 ≤ l)
    (h : ∀ᵐ z ∂Kinetic.sample D y i 0, χ z.2.1 = 0) :
    (∫ z, barrierExp l χ (z.1, z.2.1) ∂Kinetic.sample D y i 0) ≤
      (Kinetic.sample D y i 0).real univ * Real.exp (-l / 2) := by
  have := sample_finite b y i 0
  rw [← smul_eq_mul, ← integral_const]
  apply integral_mono_of_nonneg (ae_of_all _ (fun _ => (barrierExp_pos _ _ _).le))
    (integrable_const _)
  filter_upwards [h, sample_inside b y i (by norm_num : (0:ℝ) ∈ Icc 0 10)] with z hz j
  exact barrierExp_base j.1.1 hl hz

/-- The event may be an arbitrary set of positions, and the inventory
counts include no births. The threshold absorbs their contribution. -/
theorem exponential (b : Cuts.Regular D) (q : Process D y i Q) (e : Process D y 2 E)
    (k : IsCompact A) (hd : 0 < d) (sep : ∀ x ∈ U, ∀ v ∈ A, d ≤ dist x v)
    (birth : Inheritance y K) (hk : 0 ≤ K) (hl : 1 ≤ l) (f : 240 * K ≤ l)
    (ini : ∀ᵐ z ∂Kinetic.sample D y i 0, z.2.1 ∈ A)
    (ele : ∀ᵐ z ∂Kinetic.sample D y 2 0, z.2.1 ∈ A)
    (hp : 0 < P) (si : Support D y i P) (se : Support D y 2 P)
    (hi : Rate y i α) (he : Rate y 2 β)
    (hm : 0 ≤ M) (hn : 0 ≤ N)
    (mi : ∀ᵐ z ∂occupied D y i 0 10, ‖lorentz y i z‖ ≤ M)
    (ne : ∀ᵐ z ∂occupied D y 2 0 10, ‖lorentz y 2 z‖ ≤ N)
    (ti : expPrice i P d M l ≤ α) (te : expPrice 2 P d N l ≤ β) :
    arrivals Q U ≤ 3 * ((Kinetic.sample D y i 0).real univ +
      (Kinetic.sample D y 2 0).real univ) * Real.exp (-l / 2) := by
  obtain ⟨_, j, r, _⟩ := gap_barriers k hd sep
  have g := (localized k hd).2
  have w := exponential_test b q j.smooth g hp hd hm hl ti hi si mi
  have t := exponential_test b e j.smooth g hp hd hn hl te he se ne
  have u := zero_le_one.trans hl
  refine (t.transfer w b (barrierExp_cont j.smooth _) (fun _ => (barrierExp_pos _ _ _).le)
    hk birth (by linarith only [f])
    (fun z hz h => barrierExp_wall hz.1.2 u (r _ h).eq_of_nhds)).trans ?_
  have a := start_exp b u (ini.mono fun _ h => (j.zero _ h).eq_of_nhds)
  have c := start_exp b u (ele.mono fun _ h => (j.zero _ h).eq_of_nhds)
  exact (mul_le_mul_of_nonneg_left (add_le_add a c)
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
