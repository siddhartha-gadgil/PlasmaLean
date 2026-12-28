/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPlanned

/-! # Uniform errors throughout an a priori nested plan -/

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


variable {f : Space → ℝ} {δ : ℝ} {b : Space} {P : Set Space → Prop}

private theorem split_integral {f : Space → ℝ} {S T Z : Set Space}
    (p : ∀ z, 0 ≤ f z) (m : MeasurableSet S) (i : IntegrableOn f S) (j : IntegrableOn f T)
    (s : Z ⊆ S ∪ T) :
    (∫ z in Z, f z) ≤ (∫ z in S, f z) + ∫ z in T, f z := by
  refine (setIntegral_mono_set (i.union j) (ae_of_all _ p)
    (Eventually.of_forall (fun _ h => s h))).trans ?_
  rw [← sub_le_iff_le_add',← setIntegral_sdiff m (i.union j) subset_union_left]
  exact setIntegral_mono_set j (ae_of_all _ p) (Eventually.of_forall fun _ h => h.1.resolve_left h.2)


theorem Packing.block_mean (a : Packing F D r) (nf : ∀ z, 0 ≤ f z)
    (i : IntegrableOn f D)
    (unit : ∀ z ∈ D, ball z r ⊆ D →
      (∫ w in ball z r, f w) ≤ δ * volume.real (ball (0:Space) (r/4))) :
    (∫ w in blocks F r, f w) ≤ F.card * (δ * volume.real (ball (0:Space) (r/4))) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [blocks]
  | insert z G h ih =>
    have s := a.restrict (Finset.subset_insert z G)
    have w : ball z r ⊆ D :=
      (subset_iUnion₂ (s:=fun b (_ : b ∈ insert z G) => ball b r) z
        (Finset.mem_insert_self _ _)).trans a.inside
    have t := unit z (w (mem_ball_self a.positive)) w
    rw [Finset.card_insert_of_notMem h,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (split_integral nf (regular_blocks G a.positive.le).op.measurableSet
      (i.mono_set s.inside) (i.mono_set w) (by simp [blocks,union_comm])).trans
      (add_le_add (ih s) t)

/-- The estimate on the distinguished observation ball may be
nonzero. Only there do we require pointwise control. -/
theorem Layout.mean (a : Layout D r b P) (p : 0 < δ)
    (nf : ∀ z, 0 ≤ f z) (i : IntegrableOn f D)
    (level : (∫ z in D, f z) ≤ 3*δ*volume.real D)
    (unit : ∀ z ∈ D, ball z r ⊆ D →
      (∫ w in ball z r, f w) ≤ δ * volume.real (ball (0:Space) (r/4)))
    (point : ∀ᵐ z ∂volume.restrict (ball b r), f z ≤ 3*(4*δ))
    {S : Set Space} (s : P S) : (∫ z in S, f z) ≤ 3*(4*δ)*volume.real S := by
  obtain ⟨_,sub,m⟩ := a.chain.range _ s
  have v : 0 ≤ volume.real S := measureReal_nonneg
  rcases a.covered S s with k|⟨F,q,l|⟨G,j,h,z,hz,g,w⟩⟩
  · have u := setIntegral_mono_set i (ae_of_all _ nf) (Eventually.of_forall (fun _ h => sub h))
    linarith only [u,level,mul_le_mul_of_nonneg_left k p.le,mul_nonneg p.le v]
  · have u : IntegrableOn (fun _ => 3*(4*δ)) S := integrableOn_const m.bd.measure_lt_top.ne
    have h := integral_mono_ae (i.mono_set sub) u (ae_restrict_of_ae_restrict_of_subset l point)
    rwa [setIntegral_const,smul_eq_mul,mul_comm] at h
  have c := q.restrict j
  have u : ball z r ⊆ D := (subset_iUnion₂ (s:=fun b (_ : b ∈ F) => ball b r)
    z hz).trans q.inside
  have b := unit z (u (mem_ball_self q.positive)) u
  have t := c.size g m.bd.measure_lt_top.ne
  have y := split_integral nf (regular_blocks G c.positive.le).op.measurableSet
    (i.mono_set c.inside) (i.mono_set u) w
  have j : (1:ℝ) ≤ G.card := by exact_mod_cast Finset.card_pos.mpr h
  have e := mul_le_mul_of_nonneg_right j (mul_nonneg p.le
    (show 0 ≤ volume.real (ball (0:Space) (r/4)) from measureReal_nonneg))
  linarith only [y,c.block_mean nf i unit,b,e,mul_le_mul_of_nonneg_left t p.le,mul_nonneg p.le v]

end Centers

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
