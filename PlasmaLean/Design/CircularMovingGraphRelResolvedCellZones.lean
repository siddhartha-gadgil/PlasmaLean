/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedCellBounds

/-! # Pointwise homogeneous distributions in the quiet region -/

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
variable {τ β c e M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x e M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial MeteredRun LocalEnergy

open PlanarCap CompleteRun

def unmixed (x : Zone v.a c 1) (y : Zone v.a c 0.9) (Λ t : ℝ) (a : Space) : Cell :=
  if a ∈ scaledInner v.v Λ then (inventory x).cell t else
  if a ∈ scaledOuter v.v Λ then (inventory y).cell t else 0

theorem unmixed_meas (x : Zone v.a c 1) (y : Zone v.a c 0.9) (Λ : ℝ) :
    StronglyMeasurable (Function.uncurry (unmixed x y Λ)) := by
  have k : Continuous (Dilation.back Λ) := by unfold Dilation.back; fun_prop
  refine StronglyMeasurable.ite ((v.v.dom.oi.preimage k).measurableSet.preimage measurable_snd)
    (((inventory x).continuous.comp continuous_fst).stronglyMeasurable) ?_
  exact StronglyMeasurable.ite ((v.v.dom.oo.preimage k).measurableSet.preimage measurable_snd)
    (((inventory y).continuous.comp continuous_fst).stronglyMeasurable) stronglyMeasurable_const

theorem unmixed_of_local {t : ℝ} (k : Operation.LocalPiece z x y
    (scaledInner v.v Λ) (scaledOuter v.v Λ) t a) : z t a = unmixed x y Λ t a := by
  unfold unmixed
  split_ifs with i o
  · exact k.first i
  · exact k.second o i
  exact k.outside o

namespace BalancedPulse
variable (d : BalancedPulse b W S w Λ L F hi rate)

theorem constant_ae (cover : Covers b y) (g : d.evolution.Traced z)
    (sg : Sample.Singular L rate) (q : a ∈ shield v W w Λ)
    {t : ℝ} (ht : t ∈ Icc 0 10) :
    z t =ᵐ[volume.restrict (ball a 1)] (fun _ => unmixed x y Λ t a) := by
  have j := shield_out q (by norm_num : (13:ℝ) ≤ 23)
  have i₀ : a ∉ cthickening 13 (frontier (scaledInner v.v Λ)) :=
    fun r => j (cthickening_subset_of_subset _
      (subset_union_left.trans (modified_faces (w:=w) d.length W)) r)
  have i₁ : a ∉ cthickening 13 (frontier (scaledOuter v.v Λ)) :=
    fun r => j (cthickening_subset_of_subset _
      (subset_union_right.trans (modified_faces (w:=w) d.length W)) r)
  filter_upwards [d.regions cover g sg j t ht,ae_restrict_mem measurableSet_ball] with p k m
  have h := ball_subset_ball (by norm_num : (1:ℝ) ≤ 12) m
  rw [unmixed_of_local k]
  unfold unmixed
  simp only [same_side i₀ _ h,same_side i₁ _ h]

theorem constant_initial (cover : Covers b y) (g : d.evolution.Traced z)
    (sg : Sample.Singular L rate) (q : a ∈ shield v W w Λ) :
    d.origin a = unmixed x y Λ 0 a := by
  have i := d.constant_ae cover g sg q (left_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 10))
  have h := EventuallyEq.trans (ae_restrict_of_ae (d.origin_at_zero g)) i
  exact Measure.eqOn_of_ae_eq h d.origin_continuous.continuousOn continuousOn_const
    (by rw [isOpen_ball.interior_eq]; exact subset_closure) (mem_ball_self one_pos)
end BalancedPulse

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
