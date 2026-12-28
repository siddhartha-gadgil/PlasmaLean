/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockActual

/-! # Freezing the reservoirs outside a time slab -/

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

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


/-- One common realization of all marginals. The first coordinate is
the active clock. It is monotone, with causal motion relative to it. -/
structure Coupled (D : Set Space) (ρ S : ℝ → Space → ℝ)
    {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (Z : Time → Y → ℝ × Space) : Prop where
  accepted : Admitted D ρ S
  finite : IsFiniteMeasure μ
  meas : ∀ t, Measurable (Z t)
  ordered : ∀ y, (fun t => Z t y) ∈ paths (box D)
  law : ∀ t, μ.map (Z t) = Clock.total D ρ S t

theorem Admitted.couple (h : Admitted D ρ S) :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (μ : Measure Y) (Z : Time → Y → ℝ × Space),
      Coupled D ρ S μ Z := by
  obtain ⟨Y,σ,μ,Z,k,m,r,e⟩ := h.chain.realize
  exact ⟨Y,σ,μ,Z,h,k,m,r,e⟩

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {Z : Time → Y → ℝ × Space}


theorem Coupled.frozen (h : Coupled D ρ S μ Z)
    {s t : Time} (l : s ≤ t) {f : ℝ × Space → ℝ} (c : Continuous f) (m : Growing f)
    (z : ∀ u ∈ Icc s.val t.val, ∀ x, f (u,x) = 0) :
    ∀ᵐ y ∂μ, f (Z t y) = f (Z s y) := by
  obtain ⟨_,_,_,_,_,w,hc⟩ := h.accepted
  have i (u : Time) : Integrable (fun y => f (Z u y)) μ := by
    have k := (w.held hc u).int (box_compact w.reg) c
    rw [← h.law u] at k
    exact k.comp_measurable (h.meas u)
  have n : 0 ≤ᵐ[μ] (fun y => f (Z t y) - f (Z s y)) :=
    ae_of_all _ fun y => sub_nonneg.mpr (m _ _ ((h.ordered y).2 s t l))
  have e (ρ : ℝ → Space → ℝ) (u : ℝ) (hu : u ∈ Icc s.val t.val) :
      value D f ρ u = 0 := by simp only [value,z u hu,zero_mul,integral_zero]
  have p : ∫ u in s.val..t.val, value D f S u = 0 := by
    refine (intervalIntegral.integral_congr (g:=fun _ => 0) ?_).trans (by simp)
    intro u hu
    exact e S u (by rwa [uIcc_of_le (show s.val ≤ t.val from l)] at hu)
  have q : ∫ y, (f (Z t y) - f (Z s y)) ∂μ = 0 := by
    rw [integral_sub (i t) (i s),← integral_map (h.meas t).aemeasurable c.aestronglyMeasurable,
      ← integral_map (h.meas s).aemeasurable c.aestronglyMeasurable,h.law,h.law,
      w.increment hc s t l c,e ρ t.val (right_mem_Icc.mpr l),e ρ s.val (left_mem_Icc.mpr l),
      p,sub_zero,sub_zero]
  exact ((integral_eq_zero_iff_of_nonneg_ae n ((i t).sub' (i s))).mp q).mono fun _ k =>
    sub_eq_zero.mp k

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
