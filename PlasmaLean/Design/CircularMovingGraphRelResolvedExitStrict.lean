/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitSurface

/-! # First exterior passage through protected surfaces -/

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

theorem transfer_enorm (f : range X ⊆ protectedSI v W w Λ) (c : ContDiff ℝ 2 X)
    {σ : ℝ} (s : |σ| = 1) {T : Set ℝ} (m : MeasurableSet T) (u : T ⊆ I)
    (i : Fin 4) {φ : Space → ℝ} (w : Continuous φ) (v : IsotropicFlux.SymmetricWeight φ)
    (a : IntegrableOn (fun t => IsotropicFlux.moment i φ (Gross.phase x i t)) I) :
    ENNReal.ofReal (r.transfer X i φ σ T) =
      ∫⁻ t in T, ENNReal.ofReal (Gross.area X *
        (IsotropicFlux.moment i φ (Gross.phase x i t) / 4)) := by
  rw [r.transfer_area h f c s m u i w v,IsotropicFlux.pulse,mul_div_assoc,
    ← integral_div,← integral_const_mul]
  apply ofReal_integral_eq_lintegral_ofReal (((a.mono_set u).div_const 4).const_mul _)
  apply ae_of_all
  intro t
  exact mul_nonneg (integral_nonneg fun _ => norm_nonneg _)
    (div_nonneg (integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)) (by norm_num))

theorem exterior_bound {T : Set ℝ} (m : MeasurableSet T) (u : T ⊆ I)
    (o : IsOpen A) (k : Bornology.IsBounded A)
    (q : closure A ⊆ protectedSI v W w Λ) (f : range X ⊆ protectedSI v W w Λ)
    (c : ContDiff ℝ 2 X) (a : frontier A ⊆ X '' angularCell)
    {i : Fin 4} {P : Measure Gross.Tree.Kinetic.Book}
    (g : Gross.Tree.Kinetic.Dynamics D r.system i P)
    {σ : ℝ} (s : |σ| = 1) :
    P (SurfaceExit.passages A T) ≤ ENNReal.ofReal (r.transfer X i (fun _ => 1) σ T) := by
  obtain ⟨e,p,b⟩ := k.isCompact_closure.exists_cthickening_subset_open protectedSI_open q
  rw [r.transfer_enorm h f c s m u i continuous_const (fun _ _ => rfl)
    (CrossingSize.moment_integrable x i)]
  apply SurfaceExit.passage_bound g o k m u
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)]
    with δ (j : 0 < δ) t
  have l := (thickening_subset_cthickening δ A).trans
    ((cthickening_mono (le_of_lt t) A).trans ((cthickening_subset_of_subset _ subset_closure).trans b))
  exact setLIntegral_mono' m fun _ ht => r.surface_instantaneous h (u ht) o k c a j l D i

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
