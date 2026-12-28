/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockSigns

/-! # Thermal helium is absent at the perturbed launch -/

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


open Column Rel.Transfer MaxwellGroup Rel.Kernel.Local.Reaction

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)



theorem ash_zero {m : ℝ} (z : Zone a c m)
    {u : Cell} (same : Perturb.Same u ((inventory z).cell 0)) :
    rawCount u 3 = 0 := by
  have k : (initialLaw z 3).real univ = 0 := congrFun (initial_counts z) 3
  have p : Column.Measurements z ((inventory z).cell 0) 0 :=
    (inventory z).test (by norm_num : (0:ℝ) ∈ Icc 0 10)
  rw [same.count,p.number,species_zero,k,mul_zero]

theorem no_initial_ash :
    ∀ᵐ z ∂volume, (r.system.u 3).number 0 z = 0 := by
  have e := r.clear.si.initial
  rw [CompleteRun.scale_preimage,CompleteRun.scale_preimage] at e
  filter_upwards [e] with z h
  rw [Operation.number r.certified.thermal]
  change (10:ℝ)^20 * rawCount (Operation.restore r.cells 0 z) 3 = 0
  by_cases i : z ∈ Dilation.back (SI.light*Λ) ⁻¹' core v.R v.z
  · rw [ash_zero x (h.first i),mul_zero]
  by_cases o : z ∈ Dilation.back (SI.light*Λ) ⁻¹' core v.S v.w
  · rw [ash_zero y (h.second o i),mul_zero]
  rw [h.outside o,rawCount]
  have u : (∫ p, (0 : Cell) (3,p)) = 0 :=
    integral_eq_zero_of_ae (species_ae (Lp.coeFn_zero ℝ 1 Species.μ) 3)
  rw [u,mul_zero]

theorem no_launch_ash (D : Set Space) : live D (r.system.u 3).number 0 = 0 := by
  have e : stock D (r.system.u 3).number 0 = 0 := by
    refine Eq.trans ?_ (show (volume.restrict D).withDensity 0 = 0 from withDensity_zero)
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_of_ae (no_initial_ash r)] with z h
    rw [h,ENNReal.ofReal_zero]
    rfl
  rw [live,e,Measure.map_zero]

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
