/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCrossSplit

/-! # Continuous weights under short translations of a bounded detector -/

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

variable {a b : Space} {out : Bool} {e : ℝ}

theorem small_translation (bd : Bornology.IsBounded D) (cf : Continuous f)
    (pe : 0 < e) :
    ∃ δ ∈ Ioc (0:ℝ) 1, ∀ w : Space, ‖w‖ < δ →
      ∀ z ∈ thickening 1 D, f (z+w) ≤ f z + e := by
  have u := (bd.thickening (δ:=2)).isCompact_closure.uniformContinuousOn_of_continuous
    cf.continuousOn
  obtain ⟨d,p,m⟩ := Metric.uniformContinuousOn_iff.mp u e pe
  refine ⟨min d 1,⟨lt_min p zero_lt_one,min_le_right _ _⟩,?_⟩
  intro w hw z hz
  obtain ⟨x,hx,a⟩ := mem_thickening_iff.mp hz
  have h : dist (z+w) z = ‖w‖ := by simp [dist_eq_norm]
  have j : dist (z+w) x < 2 :=
    (dist_triangle _ z _).trans_lt (by linarith only [h,a,(lt_min_iff.mp hw).2])
  have q := m (z+w) (subset_closure (mem_thickening_iff.mpr ⟨x,hx,j⟩)) z
    (subset_closure (mem_thickening_iff.mpr ⟨x,hx,by linarith only [a]⟩))
    (h.trans_lt (lt_min_iff.mp hw).1)
  rw [Real.dist_eq] at q
  linarith only [(abs_lt.mp q).2]

theorem nearby_integrable (bd : Bornology.IsBounded D) (cf : Continuous f)
    (hw : ‖w‖ < 1) : IntegrableOn f (edge D out w) := by
  have b := (bd.thickening (δ:=1)).subset (edge_near (out:=out) hw)
  exact (cf.continuousOn.integrableOn_compact b.isCompact_closure).mono_set subset_closure

theorem translate_edge (reg : Cuts.Regular D) (cf : Continuous f) (hw : ‖w‖ < 1)
    (out : Bool) (k : ∀ z ∈ thickening 1 D, f (z+a) ≤ f z + e) :
    (∫ z in shift (edge D out w) a, f z) ≤
      (∫ z in edge D out w, f z) + volume.real (edge D out w)*e := by
  have b := (reg.bd.thickening (δ:=1)).subset (edge_near (out:=out) hw)
  have j := edge_meas reg.op.measurableSet out w
  have m := nearby_integrable (out:=out) reg.bd cf hw
  have n := integrableOn_const (μ:=volume) (C:=e) b.measure_lt_top.ne
  have h := nearby_integrable (out:=out) reg.bd
    (cf.comp (show Continuous (fun z : Space => z+a) by fun_prop)) hw
  rw [shift_integral j a]
  have l := setIntegral_mono_on h (m.add n) j (fun z hz => k z (edge_near hw hz))
  simp only [Pi.add_apply] at l
  rw [integral_add m n,setIntegral_const,smul_eq_mul] at l
  exact l

end Aperture

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
