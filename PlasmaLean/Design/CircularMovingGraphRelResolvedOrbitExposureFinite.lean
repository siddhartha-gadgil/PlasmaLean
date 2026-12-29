/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitExposure

/-! # The scalar exposure coefficients are finite for the realized smooth pulse -/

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


open Gross.Tree.Kinetic

namespace Orbit

variable {A D U : Set Space} {B : Space → Space} {k : Collar B}
    {K C P : ℝ} {i : Fin 4} {R : Measure Book} {r : Measurement d}

variable {V Δ : ℝ} {H : Set Space}
open Gross.Tree.Kinetic.Joint

theorem entry_finite (h : d.Preserved y r.cells)
    (obs : ObservationDomain v W w Λ A D)
    (g : Gross.Tree.Kinetic.Process D r.system i R) :
    entryDensity b i ≠ ⊤ := by
  let T := core v.pair.R v.pair.z
  let E := Dilation.back (SI.light*Λ) ⁻¹' T
  have l := mul_pos light_pos d.length
  obtain ⟨px,_⟩ := v.markers.growth (regular_core v.v.dom.inner v.v.dom.ci)
  have o : IsOpen T :=
    v.pair.one.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have w : MeasurableSet E := o.measurableSet.preimage
    (show Continuous (Dilation.back (SI.light*Λ)) by unfold Dilation.back; fun_prop).measurable
  have j : expand Λ T ⊆ shieldInner v W _ _ :=
    fun _ t => h.clear.inner (subset_closure (v.pair.nest (subset_closure t)))
  have s := physical_region d.length j
  rw [Gross.region,Dilation.scaled_region l] at s
  have e := s.trans obs.inner
  have f : volume E ≠ ⊤ := measure_ne_top_of_subset e obs.regular.bd.measure_lt_top.ne
  have vE : 0 < volume.real E := by
    rw [Dilation.volume_scale l o.measurableSet]
    exact mul_pos (pow_pos l 3) px
  have u : volume E ≠ 0 := fun a => by simp [measureReal_def,a] at vE
  have := g.finite
  have b := measure_ne_top R (arriving E)
  rw [density_entries h g w s e f] at b
  exact fun a => b (ENNReal.mul_eq_top.mpr (Or.inl ⟨u,a⟩))

theorem exposure_eq (h : d.Preserved y r.cells)
    (obs : ObservationDomain v W w Λ A D)
    (g : Gross.Tree.Kinetic.Process D r.system i R)
    {ℓ σ : ℝ} (v : 0 ≤ V) (s : 0 < σ) (l : 0 < ℓ) :
    ENNReal.ofReal (exposure b i V σ ℓ) =
      entryDensity b i + dwellDensity x i * ENNReal.ofReal V / ENNReal.ofReal (σ*ℓ) := by
  rw [exposure,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_toReal (entry_finite h obs g),ENNReal.ofReal_div_of_pos (mul_pos s l),
    ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal (show dwellDensity x i ≠ ⊤ from Grazing.phase_finite x i)]

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
