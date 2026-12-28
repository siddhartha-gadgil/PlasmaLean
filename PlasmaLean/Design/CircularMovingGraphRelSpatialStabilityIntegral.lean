/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityCover

/-! # Integrating local estimates through the two interface layers -/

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

/-- A local bound repeated on the finite cover estimates the error
on any measurable subset of its region. -/
theorem Cover.integral {D E S : Set Space} {F : Finset Space}
    {f : Space → ℝ} {A : ℝ} (h : Cover D E F)
    (ms : MeasurableSet S) (sb : S ⊆ D \ E) (pf : ∀ z, 0 ≤ f z) (pa : 0 ≤ A)
    (loc : ∀ b ∈ F, IntegrableOn f (ball b 1) ∧ (∫ z in ball b 1, f z) ≤ A) :
    (∫ z in S, f z) ≤ packing D * A := by
  classical
  let g := fun b => (ball b 1).indicator f
  let G := fun z => ∑ b ∈ F, g b z
  have ig (b) (hb : b ∈ F) : Integrable (g b) :=
    (integrable_indicator_iff measurableSet_ball).mpr (loc b hb).1
  have iG : Integrable G := integrable_finsetSum _ ig
  have pg (z b) (_ : b ∈ F) : 0 ≤ g b z := indicator_nonneg (fun a _ => pf a) _
  have pG : 0 ≤ᵐ[volume] G := ae_of_all _ fun z => Finset.sum_nonneg (pg z)
  have h₁ : f ≤ᵐ[volume.restrict S] G := by
    filter_upwards [ae_restrict_mem ms] with z hz
    obtain ⟨b,hb,hz⟩ := h.contains z (sb hz)
    exact (le_of_eq (indicator_of_mem hz f).symm).trans (Finset.single_le_sum (pg z) hb)
  refine (integral_mono_of_nonneg (ae_of_all _ pf) iG.integrableOn h₁).trans
    ((setIntegral_le_integral iG pG).trans ?_)
  unfold G
  rw [integral_finsetSum _ ig]
  refine (Finset.sum_le_sum (s:=F) (g:=fun _ => A) ?_).trans ?_
  · intro b hb
    unfold g
    rw [integral_indicator measurableSet_ball]
    exact (loc b hb).2
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right h.size pa

/-- The part near a current sheet need only satisfy a local energy
bound. This avoids assuming pointwise control on the physical fields. -/
theorem Cover.whole {D E V : Set Space} {F G : Finset Space}
    {f : Space → ℝ} {A B : ℝ} (h : Cover D E F) (c : Cover V (V \ E) G)
    (md : MeasurableSet D) (me : MeasurableSet E) (ve : E ⊆ V)
    (pf : ∀ z, 0 ≤ f z) (pa : 0 ≤ A) (pb : 0 ≤ B) (i : IntegrableOn f D)
    (loc : ∀ b ∈ F, IntegrableOn f (ball b 1) ∧ (∫ z in ball b 1, f z) ≤ A)
    (bd : ∀ b ∈ G, IntegrableOn f (ball b 1) ∧ (∫ z in ball b 1, f z) ≤ B) :
    (∫ z in D, f z) ≤ packing D * A + packing V * B := by
  have u := h.integral (md.diff me) (Subset.rfl) pf pa loc
  have a : D ∩ E ⊆ V \ (V \ E) := fun _ hz => ⟨ve hz.2,fun p => p.2 hz.2⟩
  have l := c.integral (md.inter me) a pf pb bd
  have disj : Disjoint (D \ E) (D ∩ E) := disjoint_left.mpr fun _ x y => x.2 y.2
  have eq := setIntegral_union disj (md.inter me) (i.mono_set sdiff_subset)
    (i.mono_set inter_subset_left)
  rw [show (D \ E) ∪ (D ∩ E) = D by ext; simp] at eq
  exact eq.le.trans (add_le_add u l)

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
