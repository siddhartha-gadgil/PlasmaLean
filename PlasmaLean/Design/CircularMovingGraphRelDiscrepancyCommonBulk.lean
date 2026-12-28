/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyCommonStrong
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyFlatBulk

/-! # Strong convergence of all six aligned densities on a compact patch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Common
open Column Column.Sheet Column.Change.Wedge Rotate Rel.Kernel.Local.Reaction
open Transport

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (c : Coordinates) (r : Realization T e M P D Z L d par angle H l r₀)
    {S B t C R ρ : ℝ} {U : Spacetime → Values} {A : Set Space}
    {g W : SpaceSlots} {b : Space} {m : Fin 6 → Remove.Domain → ℝ} {f : Cone.Box}
    {Y : Space → MaxwellGroup.Fiber} {H₀ : Space → Space}

open Rel.Transfer Column.Change
variable {V : ℕ → Spacetime → Values} {Q : LineSlots} {G : SpaceSlots}
    {τ : ℕ → ℝ} {v : ℕ → ℝ → Total} {a : ℕ → Space} {s : Sensors}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {I : Species.Phase → ℝ} {K C₀ : ℝ}


open Discrepancy.Comparison

def diff (τ : ℕ → ℝ) (F : Fin 6 → ℕ → Spacetime → Space → ℝ)
    (a : ℕ → Space) (z : ℕ → ℕ) (i : Fin 6) (n : ℕ) (x : XP) :=
  aligned τ F a z i n x.1 x.2 - c.phase r i x.1 x.2

theorem bulk {ι : ℕ → ℕ} {i : Fin 6} (w : Sample τ v S L C a s par F z g)
    (short : T ≤ S) (k : IsCompact A)
    (weak : Weak (Discrepancy.phase S L) (fun n y => |diff c r τ F a z i (ι n) y|)
      (Function.uncurry (W i)))
    (off : ∀ᵐ y ∂phaseMeasure T L A, W i y.1 y.2 = 0) :
    Flat.Bulk T L A (diff c r τ F a z i ∘ ι) := by
  let : IsFiniteMeasure (zone T A L) := zone_finite T L k
  have h := c.limit_box r i
  have m (n) : Measurable (diff c r τ F a z i n) :=
    (w.observations.joint i n).sub h.1
  refine ⟨fun n => m _,fun n => ?_,phase_limit weak short k off⟩
  have sub : zone T A L ≤ Discrepancy.phase S L :=
    Measure.prod_mono (Measure.restrict_mono (show sectionSet T A ⊆ Pulse.slab S from
      fun _ a => Ioo_subset_Ioo_right short a.1) le_rfl) le_rfl
  refine (integrable_const (s.v.M+r.C)).mono' (m (ι n)).aestronglyMeasurable ?_
  filter_upwards [ae_mono sub (w.observations.box i (ι n))] with x hx
  have p := h.2 x.1 x.2
  exact (norm_sub_le ..).trans (add_le_add
    ((Real.norm_of_nonneg hx.1).trans_le hx.2) ((Real.norm_of_nonneg p.1).trans_le p.2))

end Common

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
