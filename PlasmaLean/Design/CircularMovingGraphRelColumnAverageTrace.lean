/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnAverageSlice

/-! # Weak evolution of the local averages at every center -/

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

/-- A tested trace includes the initial value, the primitive, and a
uniform time modulus at the fixed test scale. -/
structure Trace (T x : ℝ) (f r : ℝ → ℝ) : Prop where
  time : 0 ≤ T
  rate : IntegrableOn r (Ioc 0 T)
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖r t‖ ≤ C
  path : f =ᵐ[volume.restrict (Ioc 0 T)] representative x r

theorem Moment.trace {T x : ℝ} {f r : ℝ × ℝ → ℝ} (m : Moment T x f r) :
    Trace T x (sectionMean f) (sectionMean r) :=
  ⟨m.nonneg,m.source.integral_prod_left,m.bound,m.law⟩

theorem Trace.congr {T x : ℝ} {f g r s : ℝ → ℝ} (j : Trace T x f r)
    (u : f =ᵐ[volume.restrict (Ioc 0 T)] g) (v : r =ᵐ[volume.restrict (Ioc 0 T)] s) :
    Trace T x g s := by
  obtain ⟨C,c,b⟩ := j.bound
  refine ⟨j.time,j.rate.congr v,⟨C,c,?_⟩,?_⟩
  · filter_upwards [v,b] with t e h
    rwa [← e]
  filter_upwards [u.symm.trans j.path,ae_restrict_mem measurableSet_Ioc] with t e h
  rw [e,representative,representative,prefixIntegral,prefixIntegral,
    integral_congr_ae (ae_mono (Measure.restrict_mono_set _
      (Ioc_subset_Ioc_right h.2)) v)]

variable {T e L C D : ℝ} {P : Parameters} {d : Calibrated}
    {ν : Fin 6 → Space → ℝ} {E B : ℝ × ℝ → Space} {u₀ : ℝ → Cell}
    {g : Fin 6 → ℝ × ℝ → Space → ℝ} {f : Species.Momentum → ℝ} {ψ : ℝ → ℝ}

variable {a b : ℝ}

/-- Smooth averages are measured at every center and both widths may
vary independently. Only the time exceptional set can depend on the center. -/
theorem local_trace (p : 0 ≤ T) (w : Kinetic.Tested T e L d P ν E B u₀ g)
    (hb : Kinetic.Bounds T C L P u₀ g)
    (bd : ∀ᵐ z ∂Planar.slab T, ‖E z‖ ≤ D ∧ ‖B z‖ ≤ D)
    (rate : ∀ i, ∃ M, AngleTest.Rate (L+1) M (ν i))
    (pa : 0 < a) (pb : 0 < b) (x : Y) (i : Fin 6) :
    let v := place i (atCenter b x.2)
    let φ := atCenter a x.1
    Trace T (start u₀ v φ)
      (fun t => sweep (slice (density L g i) t) (rectangle a b) x)
      (sectionMean (drift e L d P ν E B g v φ)) := by
  intro v φ
  apply (moment p w hb bd rate (center_probe pb x.2 i)
    ((center_smooth a x.1).of_le (by simp)) (center_compact pa x.1)).trace.congr _ EventuallyEq.rfl
  filter_upwards with t
  rw [sweep_rectangle (density_local hb.phase _ _ _) pa pb,sectionMean]
  simp_rw [state,pair_density hb.phase,slice]

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
