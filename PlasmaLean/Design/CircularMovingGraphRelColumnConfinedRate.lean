/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnConfinedSweep

/-! # Bounds at fixed smoothing scales for the angular and transport terms -/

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

local instance : (volume : Measure Y).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

namespace Confined

variable {T : ℝ} {F G : ℝ → Y → ℝ} {V : ℝ → Y → Y} {k : Y → ℝ}

theorem sum {ι X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {f : ι → ℝ → X → ℝ} (s : Finset ι) (b : ∀ i, Confined T (f i)) :
    Confined T (fun t x => ∑ i ∈ s, f i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨measurable_const,fun _ _ => ⟨_,isCompact_singleton (x:=(0:ℝ)),fun _ _ _ _ => rfl⟩⟩
  | @insert j s h ih =>
    simp only [Finset.sum_insert h]
    exact (b j).add ih

theorem diffusion (u : Confined T F) (c : ContDiff ℝ ∞ k) (s : HasCompactSupport k)
    (l : ∀ t, LocallyIntegrable (F t) volume) :
    Confined T (fun t => angular (sweep (F t) k)) := by
  unfold angular
  apply sum (f:=fun i t => rotation i (rotation i (sweep (F t) k)))
  intro i
  have d := tangent_smooth i
  have h := u.first c s l (spatial ((d.continuous_fderiv (by simp)).clm_apply d.continuous))
  have v := h.add (u.second c s l d.continuous)
  convert v using 1
  ext t x
  exact rotation_twice (sweep_smooth (l t) c s) i x

variable {N : Space → ℝ}

theorem weighted (u : Confined T F) (d : Continuous N) :
    Confined T (fun t => weightedPhase N (F t)) :=
  (spatial (d.comp continuous_snd)).mul u

theorem spin (u : Confined T F) (c : ContDiff ℝ ∞ k) (s : HasCompactSupport k)
    (l : ∀ t, LocallyIntegrable (F t) volume) (h : Line.Bounded N) (d : Continuous N)
    (j : Fin 3) : Confined T (fun t => spinError (F t) k N j) :=
  let v : Confined T (fun _ => tangent j) := spatial (tangent_smooth j).continuous
  ((u.weighted d).first c s (fun t => weighted_local h (l t)) v).sub
    ((spatial (d.comp continuous_snd)).mul (u.first c s l v))

theorem rate (u : Confined T F) (c : ContDiff ℝ ∞ k) (s : HasCompactSupport k)
    (l : ∀ t, LocallyIntegrable (F t) volume) (h : Line.Bounded N) (d : Continuous N)
    (v : Confined T V) (q : Confined T G) :
    Confined T (fun t => changeRate k N (F t) (G t) (V t)) :=
  (((u.weighted d).diffusion c s (fun t => weighted_local h (l t))).sub
    (u.gradient c s v)).add (q.smooth c.continuous s)

end Confined

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
