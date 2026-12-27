/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnAverageSmooth
public import PlasmaLean.Design.CircularMovingGraphRelColumnSourceRep

/-! # Local product coordinates for plasma densities and physical sources -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

variable {T e L C D : ℝ} {P : Parameters} {d : Calibrated}
    {ν : Fin 6 → Space → ℝ} {E B : ℝ × ℝ → Space} {u₀ : ℝ → Cell}
    {g : Fin 6 → ℝ × ℝ → Space → ℝ} {f : Species.Momentum → ℝ} {ψ : ℝ → ℝ}

variable {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {a b : ℝ}

def slice (F : ℝ × ℝ → Space → ℝ) (t : ℝ) (y : Y) := F (t,y.1) y.2

theorem slice_meas {F : ℝ × ℝ → Space → ℝ} (h : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (slice F)) :=
  h.comp (show Measurable (fun z : ℝ × Y => ((z.1,z.2.1),z.2.2)) by fun_prop)

theorem slice_local {F : ℝ × ℝ → Space → ℝ} (h : Measurable (Function.uncurry F))
    {M : ℝ} (d : ∀ z p, ‖F z p‖ ≤ M) (t : ℝ) :
    LocallyIntegrable (slice F t) volume := by
  intro y
  refine ⟨closedBall y 1,closedBall_mem_nhds _ zero_lt_one,?_⟩
  exact IntegrableOn.of_bound measure_closedBall_lt_top
    (slice_meas h).of_uncurry_left.aestronglyMeasurable M (ae_of_all _ fun _ => d _ _)

theorem SourceRep.local_pair (h : SourceRep T L d P g Q) (i : Fin 6) (t : ℝ) :
    LocallyIntegrable (slice (Q i) t) volume := by
  obtain ⟨_,_,k⟩ := h.bound
  exact slice_local (h.meas i) (k i) t

theorem density_bound (h : Kinetic.PhaseBox C g) (i : Fin 6) (L : ℝ)
    (z : ℝ × ℝ) (p : Space) : ‖density L g i z p‖ ≤ C := by
  have v := (h i).2 z p
  by_cases e : p ∈ closedBall (0:Space) L
  · rw [density,indicator_of_mem e,Real.norm_of_nonneg v.1]
    exact v.2
  rw [density,indicator_of_notMem e,norm_zero]
  exact v.1.trans v.2

theorem density_local (h : Kinetic.PhaseBox C g) (i : Fin 6) (L t : ℝ) :
    LocallyIntegrable (slice (density L g i) t) volume :=
  slice_local (density_meas h _ _) (density_bound h _ _) t

theorem sweep_int {F k : Y → ℝ} (i : LocallyIntegrable F volume)
    (c : Continuous k) (s : HasCompactSupport k) (x : Y) :
    Integrable (fun y => F y * k (x-y)) :=
  s.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) i c x

theorem sweep_rectangle {F : Y → ℝ} (i : LocallyIntegrable F volume) (pa : 0 < a)
    (pb : 0 < b) (x : Y) :
    sweep F (rectangle a b) x = ∫ y, (∫ q, F (y,q) * atCenter b x.2 q) * atCenter a x.1 y := by
  have l := sweep_int i (rectangle_smooth _ _).continuous (rectangle_compact pa pb) x
  change (∫ y, F y * rectangle a b (x-y) ∂(volume : Measure ℝ).prod volume) = _
  rw [integral_prod _ l]
  simp only [rectangle,Prod.fst_sub,Prod.snd_sub,atCenter,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with z
  ring

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
