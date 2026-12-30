/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitEntryDensity

/-! # Control the mass of all contacts by the strip volume and two scalar densities -/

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

def cost (b : Family J x (Spatial.chargeUnit ε) M 10) (i : Fin 4) (Δ : ℝ) :=
  (entryDensity b i).toReal + (dwellDensity x i).toReal / Δ

theorem cost_nonneg (b : Family J x (Spatial.chargeUnit ε) M 10)
    (i : Fin 4) (p : 0 < Δ) : 0 ≤ cost b i Δ := by unfold cost; positivity

theorem cost_identity (h : d.Preserved y r.cells)
    (g : Gross.Tree.Kinetic.Process D r.system i R)
    (m : MeasurableSet H) (q : H ⊆ protectedSI v W w Λ) (s : H ⊆ D)
    (u : volume H ≠ ⊤) (p : 0 < Δ) :
    R (arriving H) + timeMass H r.system i / ENNReal.ofReal Δ =
      ENNReal.ofReal (volume.real H * cost b i Δ) := by
  have := g.finite
  have j := measure_ne_top R (arriving H)
  rw [density_entries h g m q s u] at j
  rw [density_entries h g m q s u,density_times h i m q u,cost,mul_add,
    ENNReal.ofReal_add (by positivity) (by positivity),measureReal_def,
    ← ENNReal.toReal_mul,ENNReal.ofReal_toReal j,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_div_of_pos p,ENNReal.ofReal_toReal u,
    ENNReal.ofReal_toReal (show dwellDensity x i ≠ ⊤ from Grazing.phase_finite x i),
    ENNReal.div_eq_inv_mul,ENNReal.div_eq_inv_mul]
  ac_rfl

/-- The right hand side depends on the lifetime only through the time
integrals of the positive source and the active density. In the orbit
estimate one is free to choose a shorter horizon Δ. -/
theorem all_contacts (h : Measured r y K C) (g : Geometry k v ε U)
    (o : expand Λ k.Ω ⊆ shieldInner v W w Λ)
    (obs : ObservationDomain v W w Λ A D)
    (law : Controlled D r.system i R) (a : α i.castSucc.castSucc = 0)
    (m : Radius x i P) (p : 0 ≤ P) (q : 0 ≤ V) (sv : Speed i P V) (t : 0 < Δ)
    (n : k.width (SI.light*Λ) (Collar.coupling i) P V Δ < k.δ) :
    R (reaching U (SI.light*Λ)) ≤ ENNReal.ofReal
      ((SI.light*Λ)^3 * volume.real (k.strip (k.width (SI.light*Λ) (Collar.coupling i) P V Δ)) *
        cost b i Δ) := by
  let H := k.band (SI.light*Λ) i P V Δ
  have l := mul_pos light_pos d.length
  have w := k.band_meas (SI.light*Λ) i P V Δ
  have z : H ⊆ protectedSI v W _ _ := fun _ u => inside_zone o (k.strip_subset n u)
  have e := z.trans obs.inner
  have j : volume H ≠ ⊤ := measure_ne_top_of_subset e obs.regular.bd.measure_lt_top.ne
  have u := union_bound law.toProcess (aligned h g.identifies o) l (collisionless law a)
    (positive_life h.preserved o m law.toProcess) p q sv t n g.marks
  rw [cost_identity h.preserved law.toProcess w z e j t,Collar.band,
    Dilation.volume_scale l (k.strip_measurable _)] at u
  exact u

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
