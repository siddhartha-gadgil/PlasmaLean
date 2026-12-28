/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOperationLocal
public import PlasmaLean.Design.CircularMovingGraphRelSpatialUnits
public import PlasmaLean.Design.CircularMovingGraphCutScale

/-! # Restoring metres in the interface comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation

open Fields MeasureTheory Set Filter Topology Metric
open Flight Flight.Species Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic GraphMetric.Cuts
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

open GraphMetric Rel.Kernel

/-- Closed clearances scale exactly, including the interface itself at zero clearance. -/
theorem closed_scale {d : ℝ} (p : 0 < d) (A : Set Space) (R : ℝ) :
    cthickening (d*R) (Dilation.back d ⁻¹' A) = Dilation.back d ⁻¹' cthickening R A := by
  ext x
  rw [mem_preimage,cthickening_eq_iInter_thickening'',cthickening_eq_iInter_thickening'']
  simp only [mem_iInter]
  constructor
  · intro h ε e
    change x ∈ Dilation.back d ⁻¹' thickening ε A
    rw [← thickening_scale p]
    exact h _ (max_lt (mul_pos p ((max_lt_iff.mp e).1)) (mul_lt_mul_of_pos_left
      (max_lt_iff.mp e).2 p))
  intro h ε e
  have j : max 0 R < ε / d := max_lt (div_pos (max_lt_iff.mp e).1 p)
    ((lt_div_iff₀ p).mpr (by rw [mul_comm]; exact (max_lt_iff.mp e).2))
  have l : x ∈ Dilation.back d ⁻¹' thickening (ε/d) A := h _ j
  rwa [← thickening_scale p,mul_div_cancel₀ _ p.ne'] at l

variable {u : ℝ → Space → Cell} {a : Preparation} {c R : ℝ}
    {z : Zone a c 1} {w : Zone a c 0.9} {A O : Set Space}

/-- Microscopic agreement of the same distributions on the physical device. -/
theorem Local.si (h : Local u z w A O R) :
    Local (restore u) z w (Dilation.back SI.light ⁻¹' A)
      (Dilation.back SI.light ⁻¹' O) (SI.light*R) := by
  have p := Spatial.light_pos
  have j : QuasiMeasurePreserving (Dilation.back SI.light) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero p.ne')
  have e (t : ℝ) (x : Space) (m : LocalPiece u z w A O t (Dilation.back SI.light x)) :
      LocalPiece (restore u) z w (Dilation.back SI.light ⁻¹' A)
        (Dilation.back SI.light ⁻¹' O) t x := ⟨m.first,m.second,m.outside⟩
  refine ⟨(j.ae h.initial).mono (fun _ m => ⟨m.first,m.second,m.outside⟩),?_,?_⟩
  · intro t ht
    rw [closed_scale p]
    exact j.ae (h.exterior t ht)
  intro t ht
  rw [frontier_scale p,frontier_scale p,closed_scale p,closed_scale p]
  filter_upwards [j.ae (h.clear t ht)] with x l v y
  exact e t x (l v y)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation
