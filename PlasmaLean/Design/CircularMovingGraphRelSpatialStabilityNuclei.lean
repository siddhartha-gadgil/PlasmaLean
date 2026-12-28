/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityAdaptive

/-! # A disjoint packing inscribed in the innermost resolved cut -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

open Cuts
open Bath.Burn.Retain
namespace Centers


variable {D E : Set Space} {F : Finset Space} {r : ℝ}


def blocks (F : Finset Space) (r : ℝ) := ⋃ b ∈ F, ball b r

structure Packing (F : Finset Space) (D : Set Space) (r : ℝ) : Prop where
  positive : 0 < r
  inside : blocks F r ⊆ D
  small : (F:Set Space).PairwiseDisjoint (fun b => ball b (r/4))

theorem Packing.restrict (a : Packing F D r) {G : Finset Space} (i : G ⊆ F) :
    Packing G D r :=
  ⟨a.positive, (iUnion₂_subset fun b hb => subset_iUnion₂
    (s:=fun b (_ : b ∈ F) => ball b r) b (i hb)).trans a.inside, Set.Pairwise.mono (show (G:Set Space) ⊆ F from i) a.small⟩

theorem regular_blocks (F : Finset Space) (p : 0 ≤ r) : Regular (blocks F r) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa [blocks] using Cuts.empty
  | insert b G _ ih => simpa [blocks] using (regular_ball b p).union ih

theorem Packing.size (a : Packing F D r) {K : Set Space}
    (s : blocks F r ⊆ K) (k : volume K ≠ ⊤) :
    F.card * volume.real (ball (0:Space) (r/4)) ≤ volume.real K := by
  have i : (⋃ b ∈ F, ball b (r/4)) ⊆ K :=
    (iUnion₂_subset fun b hb => (ball_subset_ball
      (show r/4 ≤ r by linarith only [a.positive])).trans
      (subset_iUnion₂ (s:=fun b (_ : b ∈ F) => ball b r) b hb)).trans s
  have h := measureReal_mono i k
  rw [measureReal_biUnion_finset a.small (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne)] at h
  simpa only [Measure.addHaar_real_ball_center,Finset.sum_const,nsmul_eq_mul] using h

theorem pack (fd : volume D ≠ ⊤) (p : 0 < r)
    (ok : ∀ b ∈ D \ E, ball b r ⊆ D) :
    ∃ F, Packing F D r ∧ D \ E ⊆ blocks F r := by
  obtain ⟨u,hu,hd,hc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    (D \ E) id (fun _ => r/4) (r/4) (fun _ _ => le_rfl) 4 (by norm_num)
  change u.PairwiseDisjoint (fun b => ball b (r/4)) at hd
  have a (F : Finset Space) (hF : (F:Set Space) ⊆ u) : Packing F D r :=
    ⟨p,iUnion₂_subset fun b hb => ok b (hu (hF hb)),Set.Pairwise.mono hF hd⟩
  have fu : u.Finite := by
    by_contra hi
    have pos : 0 < volume.real (ball (0:Space) (r/4)) := by
      apply ENNReal.toReal_pos _ measure_ball_lt_top.ne
      exact (isOpen_ball.measure_pos volume ⟨0,mem_ball_self (by positivity)⟩).ne'
    obtain ⟨n,hn⟩ := exists_nat_gt (volume.real D / volume.real (ball (0:Space) (r/4)))
    obtain ⟨F,hF,e⟩ := Set.Infinite.exists_subset_card_eq hi n
    have w := a F hF
    exact hn.not_ge (e ▸ (le_div_iff₀ pos).mpr (w.size w.inside fd))
  refine ⟨fu.toFinset,a _ (fun _ hb => fu.mem_toFinset.mp hb),?_⟩
  intro z hz
  obtain ⟨b,hb,s⟩ := hc z hz
  change ball z (r/4) ⊆ ball b (4*(r/4)) at s
  rw [show 4*(r/4) = r by ring] at s
  exact mem_iUnion₂.mpr ⟨b,fu.mem_toFinset.mpr hb,s (mem_ball_self (by positivity))⟩

end Centers

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
