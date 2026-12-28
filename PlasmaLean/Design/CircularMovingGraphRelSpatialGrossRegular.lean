/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossSurface

/-! # Uniqueness of the two-sided thermal phase trace -/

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


namespace Gross

variable {W : Set Space} {s : SI.System W} {X : Angle → Space}

/-- The spatially constant trace can be recovered on an open neighborhood.
The exceptional spatial null set may depend on time. -/
def Flat (s : SI.System W) (X : Angle → Space) (μ : Fin 4 → ℝ → Measure Space) : Prop :=
  ∃ U, IsOpen U ∧ range X ⊆ U ∧ ∀ t ∈ I, ∀ᵐ z ∂volume.restrict U, ∀ i,
    SI.phase (s.u i) t z = μ i t

theorem Flat.unique {μ ν : Fin 4 → ℝ → Measure Space} (h : Flat s X μ) (k : Flat s X ν)
    (i : Fin 4) {t : ℝ} (ht : t ∈ I) : μ i t = ν i t := by
  obtain ⟨U,m,f,a⟩ := h
  obtain ⟨V,n,g,b⟩ := k
  have p := (m.inter n).measure_pos volume
    ⟨X 0,f (mem_range_self _),g (mem_range_self _)⟩
  have both : ∀ᵐ z ∂volume.restrict (U ∩ V),
      SI.phase (s.u i) t z = μ i t ∧ SI.phase (s.u i) t z = ν i t := by
    filter_upwards [ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (a t ht),
      ae_mono (Measure.restrict_mono inter_subset_right le_rfl) (b t ht)] with z e d
    exact ⟨e i,d i⟩
  obtain ⟨_,_,u,v⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae p.ne' both
  exact u.symm.trans v

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s₀ : Sensors}
  {rate : Fin 6 → ℝ → ℝ}

variable (r : MeteredRun v H x y ε P P₀ R N Q L s₀ rate W C Λ tol)


theorem flat (pl : 0 < Λ) (sub : range X ⊆ quietCore v (SI.light*Λ)) :
    Flat r.system X (phase x) :=
  ⟨quietCore v (SI.light*Λ),quiet_open _ (mul_pos light_pos pl),sub,fun _ ht => quiet x r pl ht⟩

theorem Flat.surface_eq {μ : Fin 4 → ℝ → Measure Space} (h : Flat s X (phase x))
    (k : Flat s X μ) (i : Fin 4) {w : Space → ℝ} (c : ContDiff ℝ 2 X) (hw : Continuous w)
    {J : Set ℝ} (m : MeasurableSet J) (sub : J ⊆ I) :
    amount x X i w J = ∫ q in angles, ∫ t in J, rateAt X i w q (μ i t) := by
  rw [surface x X i w c hw m sub]
  apply integral_congr_ae
  filter_upwards with q
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem m] with t ht
  rw [h.unique k i (sub ht)]

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
