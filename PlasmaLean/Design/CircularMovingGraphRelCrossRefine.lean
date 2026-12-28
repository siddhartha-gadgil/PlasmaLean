/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCrossWeighted

/-! # Pass from the strip estimate to existence of each one-way limit -/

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

variable {B h : ℝ}

theorem step_bound (hv : ‖v‖ < B) (ph : 0 ≤ h) :
    ‖h • v‖ ≤ B*h := by
  rw [norm_smul,Real.norm_of_nonneg ph,mul_comm]
  exact mul_le_mul_of_nonneg_right hv.le ph

theorem sample_refines (reg : Cuts.Regular D) (pc : 0 < C) (k : LayerBound D C)
    (cf : Continuous f) (pf : ∀ z, 0 ≤ f z) (hv : ‖v‖ < B)
    (out : Bool) (e : ℝ) (pe : 0 < e) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Refines (sample D f v out) s e := by
  have p := (norm_nonneg _).trans_lt hv
  have q : 0 < e/(C*B) := by positivity
  obtain ⟨δ,hδ,m⟩ := small_translation reg.bd cf q
  filter_upwards [(nhdsGT_basis 0).mem_of_mem (div_pos hδ.1 p)] with s hs
  intro a b pa pb l
  have u : B*s < δ := (lt_div_iff₀' p).mp hs.2
  have ca : B*a < δ := (mul_le_mul_of_nonneg_left (by linarith only [l,pb] : a ≤ s) p.le).trans_lt u
  have cb : B*b < δ := (mul_le_mul_of_nonneg_left (by linarith only [l,pa] : b ≤ s) p.le).trans_lt u
  have ha := (step_bound hv pa).trans_lt ca
  have hb := (step_bound hv pb).trans_lt cb
  unfold sample
  rw [add_smul]
  refine (almost_subadditive reg cf pf out (ha.trans_le hδ.2)
    (hb.trans_le hδ.2) (m _ ha)).trans (add_le_add_right ?_ _)
  exact (mul_le_mul_of_nonneg_right (edge_control pc k out hv pb (cb.le.trans hδ.2))
    q.le).trans_eq (by field_simp)

theorem sample_bounds (pc : 0 < C) (k : LayerBound D C)
    (hf : ∀ z, f z ∈ Icc 0 H) (hv : ‖v‖ < B)
    (out : Bool) (ph : 0 ≤ h) (hs : B*h ≤ 1) :
    sample D f v out h ∈ Icc 0 ((H*C*B)*h) := by
  rcases ph.eq_or_lt with rfl|p
  · cases out <;> simp [sample,edge,shift]
  have t : ‖h • v‖ < B*h := by
    rw [norm_smul,Real.norm_of_nonneg p.le,mul_comm]
    exact mul_lt_mul_of_pos_right hv p
  rw [show H*C*B*h = H*(C*(B*h)) by ring]
  obtain ⟨a,b⟩ := both_bounded pc k ⟨(norm_nonneg _).trans_lt t,hs⟩ t hf
  cases out
  · exact b
  exact a

end Aperture

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
