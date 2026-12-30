/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodPull

/-! # Preservation of the shell period for the actual spectral traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open PlasmaLean.Circular.Construction.Flow.Persist
open Stress Fields.QSRank SmoothBoundary Forms Control Newtonian
open InnerProductSpace Module Frequency CurvedFace
open scoped ContDiff Convolution
namespace PeriodAudit

theorem on_trace {i : CurvedFace} {U : Set Space} (a : Approach i U)
    [IsFiniteMeasure (volume.restrict U)] (m : MeasurableSet U) {B : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)} {A : SurfacePair → VectorModes}
    {t : SurfacePair} {x : ScalarModes} (h : TraceWitness D U B i A t x)
    {V : Set Space} (ov : IsOpen V) (iv : range i.toTestFace.map ⊆ V)
    (c : ContDiffOn ℝ 1 B V) (l ψ : ℝ) :
    tracePeriod i l (x,A t) ψ = Stress.meridional i.toTestFace.map (l • B) ψ := by
  obtain ⟨u,Ψ,P,S,_,r,y,p,e,v⟩ := h
  have m := pull_period a m r u y p ov iv c ψ
  unfold tracePeriod Stress.meridional
  dsimp only
  simp_rw [v,← e,Pi.smul_apply,real_inner_smul_left]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  exact congrArg (l * ·) m

theorem scale (i : CurvedFace) (l a : ℝ) (x : ScalarModes) (A : VectorModes) (ψ : ℝ) :
    tracePeriod i l (x,a • A) ψ = a * tracePeriod i l (x,A) ψ := by
  unfold tracePeriod
  dsimp only
  simp_rw [map_smul,real_inner_smul_left]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,mul_left_comm]

theorem match_period {i : CurvedFace} {x : ScalarModes} {A : VectorModes}
    {M : Plane → Space} {l : ℝ} {B : Space → Space}
    (e : M = i.chart (synthesis 19 x)) (p : ∀ q, B (M q) = l • evaluated A q) (ψ : ℝ) :
    Stress.meridional M B ψ = tracePeriod i l (x,A) ψ := by
  unfold Stress.meridional
  simp_rw [p,e]
  rfl

theorem has_side (i : CurvedFace) (oi : i.Outward (core i.R i.z)) :
    Approach i (core i.R i.z) := by
  have op : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  obtain ⟨s,ps,hs⟩ := oi
  refine ⟨𝓝[<] 0,inferInstance,nhdsWithin_le_nhds,?_⟩
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr ps)] with t ht q
  rw [op.interior_eq]
  simpa using (hs (-t) ⟨neg_pos.mpr ht.2,neg_lt.mp ht.1⟩ q).1

end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
