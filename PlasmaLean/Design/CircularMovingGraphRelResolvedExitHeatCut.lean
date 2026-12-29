/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitHeatLimit
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitAveragedHeat

/-! # Outward SI kinetic energy charged at most once per history -/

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

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Gross.Clock Gross.Cone
variable {D : Set Space}

namespace Measurement
open SurfaceExit
variable (r : Measurement d)
variable (h : d.Preserved y r.cells)
include h

theorem heat_instantaneous {t : ℝ} (ht : t ∈ I)
    (o : IsOpen A) (k : Bornology.IsBounded A)
    (c : ContDiff ℝ 2 X) (u : frontier A ⊆ X '' angularCell) (p : 0 < δ)
    (q : thickening δ A ⊆ protectedSI v W w Λ) (D : Set Space) (i : Fin 4) :
    (∫⁻ s, SurfaceExit.weighted i (fraction δ A) s ∂Gross.Tree.Kinetic.sample D r.system i t) ≤
      ENNReal.ofReal (Gross.area X *
        (IsotropicFlux.moment i (SI.kinetic i) (Gross.phase x i t) / 4)) := by
  have g : ContDiff ℝ 1 (fraction δ A) := (smooth_fraction k p).of_le (by norm_num)
  refine r.weighted_instantaneous h ht o k c u p q D i
    (SurfaceExit.weighted_meas g) (expected_heat x ht i _) ?_
  intro z j v
  simp [SurfaceExit.weighted,SurfaceExit.charge,SurfaceExit.cost,j]

variable {K : ℝ} (j : ExactFields r K)

include j
omit h in
theorem protected_electric (t : ℝ) (x : Space) (a : x ∈ protectedSI v W w Λ) :
    r.system.E t x = 0 :=
  (j.fixed t x (.inr (show Spatial.back x ∈ shieldInner v W w Λ from a).2)).1

theorem carried_bound {T : Set ℝ} (m : MeasurableSet T) (u : T ⊆ I)
    (o : IsOpen A) (k : Bornology.IsBounded A)
    (q : closure A ⊆ protectedSI v W w Λ) (f : range X ⊆ protectedSI v W w Λ)
    (c : ContDiff ℝ 2 X) (a : frontier A ⊆ X '' angularCell)
    {i : Fin 4} {P : Measure Gross.Tree.Kinetic.Book}
    (g : Gross.Tree.Kinetic.Dynamics D r.system i P)
    {σ : ℝ} (s : |σ| = 1) :
    (∫⁻ z, SurfaceExit.carried i A T z ∂P) ≤ ENNReal.ofReal (r.transfer X i (SI.kinetic i) σ T) := by
  obtain ⟨e,p,b⟩ := k.isCompact_closure.exists_cthickening_subset_open protectedSI_open q
  have l := (SI.smooth i).continuous
  rw [r.transfer_enorm h f c s m u i l (IsotropicFlux.kinetic i)
    (SurfaceExit.moment_integrable x i l)]
  apply SurfaceExit.heat_bound g o k m u protectedSI_open q (r.protected_electric j)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)]
    with δ (v : 0 < δ) t
  have l := (thickening_subset_cthickening δ A).trans
    ((cthickening_mono (le_of_lt t) A).trans ((cthickening_subset_of_subset _ subset_closure).trans b))
  exact setLIntegral_mono' m fun _ ht => r.heat_instantaneous h (u ht) o k c a v l D i

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
