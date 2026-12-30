/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFatou
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitHeatCut

/-! # One-way passages are bounded by the integrated kinetic flux -/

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

namespace Orbit.Magnetic.Passage.Rice
open Gross.Tree Gross.Tree.Kinetic

variable {i : Fin 4} {P : Measure Book} {r : Measurement d}

theorem instantaneous (h : d.Preserved y r.cells) {t : ℝ} (ht : t ∈ I)
    (o : IsOpen A) (k : Bornology.IsBounded A)
    (c : ContDiff ℝ 2 X) (u : frontier A ⊆ X '' angularCell) (p : 0 < δ)
    (q : thickening δ A ⊆ protectedSI v W w Λ)
    (D : Set Space) (i : Fin 4) {σ : ℝ} (s : |σ| = 1) :
    (∫⁻ v, SurfaceExit.charge i (fun x => σ * fraction δ A x) v
        ∂Kinetic.sample D r.system i t) ≤
      ENNReal.ofReal (Gross.area X *
        (IsotropicFlux.moment i (fun _ => 1) (Gross.phase x i t) / 4)) := by
  have g : ContDiff ℝ 1 (fraction δ A) := (smooth_fraction k p).of_le (by norm_num)
  refine r.weighted_instantaneous h ht o k c u p q D i
    (SurfaceExit.charge_meas (contDiff_const.mul g)) ?_ ?_
  · intro z
    rw [SurfaceExit.expected_charge x ht i]
    have e := ((g.differentiable one_ne_zero z).hasFDerivAt.const_mul σ).fderiv
    rw [e,eNorm_smul,show ‖σ‖ₑ = 1 by simp [← ofReal_norm,s],one_mul]
  intro z j v
  have e := ((g.differentiable one_ne_zero z).hasFDerivAt.const_mul σ).fderiv
  simp [SurfaceExit.charge,SurfaceExit.cost,e,j]

theorem counted_upper (h : d.Preserved y r.cells)
    (reg : Cuts.Regular D) (a : Cuts.Regular A)
    (o : IsOpen A) (k : Bornology.IsBounded A)
    (q : closure A ⊆ protectedSI v W w Λ) (f : range X ⊆ protectedSI v W w Λ)
    (c : ContDiff ℝ 2 X) (v : frontier A ⊆ X '' angularCell)
    (g : Dynamics D r.system i P) {σ : ℝ} (s : |σ| = 1) :
    (∫⁻ z, passages A σ z ∂P) ≤ ENNReal.ofReal (r.transfer X i (fun _ => 1) σ I) := by
  obtain ⟨e,p,b⟩ := k.isCompact_closure.exists_cthickening_subset_open protectedSI_open q
  rw [r.transfer_enorm h f c s measurableSet_Icc Subset.rfl i continuous_const
    (fun _ _ => rfl) (SurfaceExit.moment_integrable x i continuous_const)]
  apply upper reg a o k g
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)]
    with δ (z : 0 < δ) t
  have l := (thickening_subset_cthickening δ A).trans
    ((cthickening_mono (le_of_lt t) A).trans ((cthickening_subset_of_subset _ subset_closure).trans b))
  exact setLIntegral_mono' measurableSet_Icc fun _ ht => instantaneous h ht o k c v z l D i s

end Orbit.Magnetic.Passage.Rice
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
