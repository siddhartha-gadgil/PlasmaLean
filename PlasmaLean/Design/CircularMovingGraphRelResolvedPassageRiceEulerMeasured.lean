/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerMomentum

/-! # Agreement with the protected one-way crossing measurement -/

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

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

/-- Use isotropy only at the end. The chosen one-way normal reading `σ`
agrees with either conventional orientation `s` in the measured transfer. -/
theorem Chart.measured (j : Chart A X) (r : Measurement d) (h : d.Preserved y r.cells)
    (f : Set.range X ⊆ protectedSI v W w Λ)
    (i : Fin 4) {σ s : ℝ} (p : |σ| = 1) (a : |s| = 1) :
    j.positive x i σ = r.transfer X i (fun _ => 1) s I := by
  rw [j.angular_first,Measurement.transfer]
  apply integral_congr_ae
  filter_upwards with q
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [r.phase_quiet h ht (f (mem_range_self q)) i,integral_const_mul,oneWay]
  have proj (V : Space) := SurfaceExit.projected (v:=v) x ht i V
    (φ:=fun _ => 1) continuous_const (fun _ _ => rfl)
  have k := proj ((-σ) • j.N q)
  have m := proj (s • Gross.normal X q)
  simp only [real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_neg,p,a,j.unit,
    abs_one,one_mul] at k m
  simp only [speed,abs_one,one_mul,k,m]

theorem Chart.transfer_approx (j : Chart A X) (r : Measurement d) (h : d.Preserved y r.cells)
    (reg : Cuts.Regular D) (q : closure A ⊆ protectedSI v W w Λ)
    (f : Set.range X ⊆ protectedSI v W w Λ) (g : protectedSI v W w Λ ⊆ D)
    (i : Fin 4) {σ s : ℝ} (p : |σ| = 1) (a : |s| = 1) :
    Approx D A r.system i σ (r.transfer X i (fun _ => 1) s I) := by
  rw [← j.measured r h f i p a]
  exact j.approximate r h reg q g i σ

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
