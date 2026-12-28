/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCrossRefine

/-! # One-way flux through a boundary with a linear volume bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Grey


namespace Aperture

variable {D : Set Space} {C H r : ℝ} {v w : Space} {f : Space → ℝ}

def oneWay (D : Set Space) (f : Space → ℝ) (v : Space) (out : Bool) :=
  liminf (fun h => sample D f v out h / h) (𝓝[>] 0)

variable {B : ℝ}

theorem sample_small (pc : 0 < C) (k : LayerBound D C)
    (hf : ∀ z, f z ∈ Icc 0 H) (hv : ‖v‖ < B) (out : Bool)
    {h : ℝ} (ph : 0 < h) (hs : B*h ≤ 1) :
    sample D f v out h / h ∈ Icc 0 (H*C*B) := by
  obtain ⟨a,d⟩ := sample_bounds pc k hf hv out ph.le hs
  exact ⟨div_nonneg a ph.le,(div_le_iff₀ ph).mpr d⟩

theorem oneWay_limit (reg : Cuts.Regular D) (pc : 0 < C) (k : LayerBound D C)
    (cf : Continuous f) (hf : ∀ z, f z ∈ Icc 0 H)
    (hv : ‖v‖ < B) (out : Bool) :
    Tendsto (fun h => sample D f v out h / h) (𝓝[>] 0) (𝓝 (oneWay D f v out)) ∧
    oneWay D f v out ∈ Icc 0 (H*C*B) := by
  have p := (norm_nonneg _).trans_lt hv
  have q := (hf 0).1.trans (hf 0).2
  have d (h : ℝ) (hh : h ∈ Icc 0 (1/B)) : B*h ≤ 1 := (le_div_iff₀' p).mp hh.2
  have t : Tendsto (fun h => sample D f v out h / h) (𝓝[>] 0) (𝓝 (oneWay D f v out)) :=
    fine_limit (one_div_pos.mpr p) (show 0 ≤ H*C*B by positivity)
      (fun h hh => sample_bounds pc k hf hv out hh.1 (d h hh))
      (sample_refines reg pc k cf (fun z => (hf z).1) hv out)
  refine ⟨t,isClosed_Icc.mem_of_tendsto t ?_⟩
  filter_upwards [(nhdsGT_basis 0).mem_of_mem (one_div_pos.mpr p)] with h hh
  exact sample_small pc k hf hv out hh.1 (d h ⟨hh.1.le,hh.2.le⟩)

end Aperture

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
