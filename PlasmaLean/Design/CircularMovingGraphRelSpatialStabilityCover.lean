/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPair

/-! # From causal balls to the entire pressure region -/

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

namespace Stability

/-- The bound for the number of covering balls is independent of
the phase, the species and the time at which one reads out an error. -/
def packing (D : Set Space) : ℝ :=
  volume.real D / volume.real (ball (0:Space) (1/4))

theorem packing_nonneg (D : Set Space) : 0 ≤ packing D :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

structure Cover (D E : Set Space) (F : Finset Space) : Prop where
  inside : (F : Set Space) ⊆ D \ E
  contains : ∀ z ∈ D \ E, ∃ b ∈ F, z ∈ ball b 1
  size : (F.card : ℝ) ≤ packing D

/-- Pack disjoint quarter-unit balls in the pressure region. The
enlargements cover the part exterior to the exceptional set. -/
theorem pack {D E : Set Space} (fd : volume D ≠ ⊤)
    (ok : ∀ b ∈ D \ E, ball b 1 ⊆ D) : ∃ F, Cover D E F := by
  obtain ⟨u,hu,hd,hc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    (D \ E) id (fun _ => (1/4:ℝ)) (1/4) (fun _ _ => le_rfl) 4 (by norm_num)
  change u.PairwiseDisjoint (fun b => ball b (1/4)) at hd
  have size (F : Finset Space) (hF : (F:Set Space) ⊆ u) : (F.card : ℝ) ≤ packing D := by
    have pos : 0 < volume.real (ball (0:Space) (1/4)) := by
      apply ENNReal.toReal_pos _ measure_ball_lt_top.ne
      exact (isOpen_ball.measure_pos volume ⟨0,mem_ball_self (by norm_num)⟩).ne'
    apply (le_div_iff₀ pos).mpr
    have inc : (⋃ b ∈ F, ball b (1/4)) ⊆ D :=
      iUnion₂_subset fun b hb => (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1)).trans
        (ok b (hu (hF hb)))
    have h := measureReal_mono inc fd
    have d : (F:Set Space).PairwiseDisjoint (fun b => ball b (1/4)) :=
      Set.Pairwise.mono hF hd
    rw [measureReal_biUnion_finset d (fun _ _ => measurableSet_ball)
      (fun _ _ => measure_ball_lt_top.ne)] at h
    simpa only [Measure.addHaar_real_ball_center,Finset.sum_const,nsmul_eq_mul] using h
  have fu : u.Finite := by
    by_contra hi
    obtain ⟨n,hn⟩ := exists_nat_gt (packing D)
    obtain ⟨F,hF,e⟩ := Set.Infinite.exists_subset_card_eq hi n
    exact hn.not_ge (e ▸ size F hF)
  refine ⟨fu.toFinset,fun b hb => hu (fu.mem_toFinset.mp hb),?_,
    size _ (fun b hb => fu.mem_toFinset.mp hb)⟩
  intro z hz
  obtain ⟨b,hb,s⟩ := hc z hz
  refine ⟨b,fu.mem_toFinset.mpr hb,?_⟩
  norm_num at s
  exact s (mem_ball_self (by norm_num))


end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
