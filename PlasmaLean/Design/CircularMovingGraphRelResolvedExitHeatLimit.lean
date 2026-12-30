/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitCarried

/-! # The kinetic-energy inequality for the actual escape observable -/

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

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
namespace SurfaceExit
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

open Gross.Cone

open Mollifier

theorem heat_bound (p : Gross.Tree.Kinetic.Dynamics D y i P)
    (o : IsOpen A) (k : Bornology.IsBounded A) (m : MeasurableSet T) (u : T ⊆ I)
    {U : Set Space} (v : IsOpen U) (j : closure A ⊆ U)
    (e : ∀ t x, x ∈ U → y.E t x = 0)
    {C : ℝ≥0∞} (h : ∀ᶠ δ in 𝓝[>] (0:ℝ),
      (∫⁻ t in T, ∫⁻ s, weighted i (fraction δ A) s ∂Gross.Tree.Kinetic.sample D y i t) ≤ C) :
    (∫⁻ z, carried i A T z ∂P) ≤ C := by
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  have l : Tendsto d atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => show 0 < d n by unfold d; positivity⟩
  have c (n : ℕ) : ContDiff ℝ 1 (fraction (d n) A) :=
    (smooth_fraction k (show 0 < d n by unfold d; positivity)).of_le (by norm_num)
  let f := fun n => accrued (weighted i (fraction (d n) A)) T
  have g (n : ℕ) : Measurable (f n) := accrued_meas (weighted_meas (c n))
  calc
    (∫⁻ z, carried i A T z ∂P) ≤ ∫⁻ z, liminf (fun n => f n z) atTop ∂P := by
      apply lintegral_mono_ae
      filter_upwards [p.motion] with z hz
      apply iSup_le
      intro r
      apply iSup_le
      intro s
      by_cases b : z ∈ eligible A T r s
      · rw [indicator_of_mem b]
        exact le_liminf_of_le (h:=l.eventually (weighted_test hz o v j e k b))
      rw [indicator_of_notMem b]
      exact zero_le
    _ ≤ liminf (fun n => ∫⁻ z, f n z ∂P) atTop := lintegral_liminf_le g
    _ ≤ C := by
      refine liminf_le_of_frequently_le ?_
      apply Eventually.frequently
      filter_upwards [l.eventually h] with n t
      unfold f
      rw [occupation p.toProcess m u (weighted_meas (c n))]
      exact t

end SurfaceExit

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
