/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockExit

/-! # Spatially uniform measured stocks and net production in the protected core -/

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


open Column Rel.Kernel.Local.Reaction

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)



theorem steady_count (pl : 0 < Λ) (i : Fin 4) :
    Uniform (quietCore v (SI.light*Λ)) (r.system.u i).number := by
  intro t ht
  refine ⟨(Gross.phase x i t).real univ,?_⟩
  filter_upwards [Gross.quiet x r pl ht] with z h
  rw [SI.phase_number,h i]

theorem steady_kinetic (pl : 0 < Λ) (i : Fin 4) :
    Uniform (quietCore v (SI.light*Λ)) ((r.system.u i).moment (SI.kinetic i)) := by
  intro t ht
  refine ⟨∫ p, SI.kinetic i p ∂Gross.phase x i t,?_⟩
  filter_upwards [Gross.quiet x r pl ht] with z h
  rw [← h i,SI.phase_test,Capped.moment,PhaseMoment.mean]
  apply integral_congr_ae
  filter_upwards with p
  rw [part,smul_eq_mul,mul_comm]

theorem steady_work (pl : 0 < Λ) (i : Fin 4) :
    Uniform (quietCore v (SI.light*Λ)) (r.system.work i) := by
  intro t ht
  refine ⟨0,?_⟩
  filter_upwards [Gross.quiet x r pl ht] with z h
  have f : r.system.Fixed x ht z := fun j => (h j).trans (phase_eq x j ht)
  rw [SI.System.work,f.quiet,inner_zero_right,mul_zero]

theorem steady_law (pl : 0 < Λ) {t : ℝ} (ht : t ∈ I) :
    ∀ᵐ z ∂volume.restrict (quietCore v (SI.light*Λ)),
      Operation.restore r.cells t z = (inventory x).cell t := by
  filter_upwards [ae_restrict_mem (quiet_open v (mul_pos light_pos pl)).measurableSet,
    ae_restrict_of_ae (r.phase_off ht)] with z hz h
  have k : z ∉ MeteredRun.collar v (SI.light*Λ) (SI.light*13) :=
    fun bad => hz.2 (cthickening_mono
      (mul_le_mul_of_nonneg_left (by norm_num : (13:ℝ) ≤ 23) light_pos.le) _ bad)
  exact (h k).first hz.1

theorem steady_source (pl : 0 < Λ) (i : Fin 4) :
    Uniform (quietCore v (SI.light*Λ)) (r.system.source i) := by
  intro t ht
  refine ⟨10^20 * ∫ p, Rel.Transfer.rawLaw a.p P ((inventory x).cell t) (i.castSucc.castSucc,p),?_⟩
  filter_upwards [steady_law r pl ht] with z h
  rw [Operation.source r.certified.thermal,h]

theorem steady_born (pl : 0 < Λ) (i : Fin 4) :
    Uniform (quietCore v (SI.light*Λ)) (r.system.born i) := by
  intro t ht
  refine ⟨10^20 * Fusion.keV * Operation.kinetic a.p P ((inventory x).cell t) i.castSucc.castSucc,?_⟩
  filter_upwards [steady_law r pl ht] with z h
  rw [Operation.born r.certified.thermal,h]

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
