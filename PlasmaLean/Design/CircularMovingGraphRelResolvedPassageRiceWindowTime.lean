/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceWindowReading
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassIntegral

/-! # Occupation and evenness on arbitrary physical time windows -/


@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

variable {B : Space → Space} {k : Collar B} {U V : Set Space} {r₀ : Patch k U}
    {t : ℝ} {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ} {N : ℝ}

variable {P : Measure Book} {K C E Y : ℝ} {r : Measurement d}
open Gross.Tree Gross.Transition
namespace IntervalTest
variable {Δ δ s : ℝ}

def slab (T : Set ℝ) := {x : Gross.Tree.Kinetic.State | x.1 ∈ T}

theorem slab_meas {T : Set ℝ} (u : MeasurableSet T) : MeasurableSet (slab T) :=
  u.preimage measurable_fst

theorem weighted_time (r : Measurement d) (h : d.Preserved y r.cells)
    (reg : Cuts.Regular D) (l : 0 < ℓ) (m : MeasurableSet A) (u : MeasurableSet U)
    (q : Gross.region A ℓ ⊆ protectedSI v W w Λ) (g : Gross.region A ℓ ⊆ D)
    (f : Space → ℝ≥0∞) (mf : Measurable f) (i : Fin 4) {T : Set ℝ}
    (j : MeasurableSet T) (v : T ⊆ I) :
    (∫⁻ s in slab T, test A ℓ U f s ∂occupied D r.system i 0 10) =
      (ENNReal.ofReal (ℓ^3) * ∫⁻ z in A, f z) * ∫⁻ t in T, Gross.phase x i t U := by
  have y := test_meas l m u mf
  have k := slab_meas j
  rw [← lintegral_indicator k,
    Gross.Tree.Kinetic.Joint.Renewal.full_occupation reg _ _ (y.indicator k),
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (a:=(0:ℝ)) (b:=10) (μ:=volume)),
    ← lintegral_const_mul _ (phase_meas x i u),
    ← Measure.restrict_restrict_of_subset v,← lintegral_indicator j]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  by_cases b : t ∈ T
  · rw [indicator_of_mem b,← sample_eq r h l m u q g f mf i ht,
      Crossing.snapshot _ _ _ _ (y.indicator k),Crossing.snapshot _ _ _ _ y]
    simp [slab,b]
  rw [indicator_of_notMem b,Crossing.snapshot _ _ _ _ (y.indicator k)]
  simp [slab,b]

theorem even_time (r : Measurement d) (h : d.Preserved y r.cells)
    (reg : Cuts.Regular D) (i : Fin 4) (f g : Gross.Tree.Kinetic.State → ℝ)
    (ig : Integrable f (occupied D r.system i 0 10))
    (e : ∀ s, f s + f (reflect (protectedSI v W w Λ) s) = 2 * g s)
    {T : Set ℝ} (j : MeasurableSet T) :
    IntegrableOn g (slab T) (occupied D r.system i 0 10) ∧
    (∫ s in slab T, f s ∂occupied D r.system i 0 10) =
      ∫ s in slab T, g s ∂occupied D r.system i 0 10 := by
  have wt := slab_meas j
  have a : ∀ s, (slab T).indicator f s +
      (slab T).indicator f (reflect (protectedSI v W w Λ) s) =
        2 * (slab T).indicator g s := by
    intro s
    have p : (reflect (protectedSI v W w Λ) s).1 = s.1 := by unfold reflect; split <;> rfl
    by_cases t : s.1 ∈ T
    · simpa only [slab,indicator,mem_ofPred,p,ite_eq_left t] using e s
    simp [slab,indicator,p,t]
  obtain ⟨b,c⟩ := even_part r h reg i _ ((slab T).indicator g) (ig.indicator wt) a
  rw [integral_indicator wt,integral_indicator wt] at c
  exact ⟨(integrable_indicator_iff wt).mp b,c⟩

end IntervalTest
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
