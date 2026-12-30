/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitAccrued

/-! # From mollified tests to a kinetic strict-exit bound on arbitrary cuts -/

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

theorem event_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Set Ω}
    {f : ℕ → Ω → ℝ≥0∞} {C : ℝ≥0∞} (m : ∀ n, Measurable (f n))
    (a : ∀ᵐ z ∂μ, z ∈ A → ∀ᶠ n in atTop, 1 ≤ f n z) (l : ∀ᶠ n in atTop, (∫⁻ z, f n z ∂μ) ≤ C) :
    μ A ≤ C := by
  let g := fun z => liminf (fun n => f n z) atTop
  have h : Measurable g := Measurable.liminf m
  have t : ∀ᵐ z ∂μ.restrict A, 1 ≤ g z :=
    (ae_restrict_iff (measurableSet_le measurable_const h)).mpr
      (a.mono fun _ r j => le_liminf_of_le (h:=r j))
  calc
    μ A = ∫⁻ _ in A, (1:ℝ≥0∞) ∂μ := by simp
    _ ≤ ∫⁻ z in A, g z ∂μ := lintegral_mono_ae t
    _ ≤ ∫⁻ z, g z ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ liminf (fun n => ∫⁻ z, f n z ∂μ) atTop := lintegral_liminf_le m
    _ ≤ C := liminf_le_of_frequently_le l.frequently


open Mollifier

theorem passage_bound (p : Gross.Tree.Kinetic.Dynamics D y i P)
    (o : IsOpen A) (k : Bornology.IsBounded A) (m : MeasurableSet T) (u : T ⊆ I)
    {C : ℝ≥0∞} (h : ∀ᶠ δ in 𝓝[>] (0:ℝ),
      (∫⁻ t in T, ∫⁻ s, charge i (fraction δ A) s ∂Gross.Tree.Kinetic.sample D y i t) ≤ C) :
    P (passages A T) ≤ C := by
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  have l : Tendsto d atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => show 0 < d n by unfold d; positivity⟩
  have c (n : ℕ) : ContDiff ℝ 1 (fraction (d n) A) :=
    (smooth_fraction k (show 0 < d n by unfold d; positivity)).of_le (by norm_num)
  apply event_bound (f:=fun n => accrued (charge i (fraction (d n) A)) T)
    (fun n => accrued_meas (charge_meas (c n))) (p.motion.mono fun _ a j =>
      l.eventually (test a o k j))
  filter_upwards [l.eventually h] with n t
  rw [occupation p.toProcess m u (charge_meas (c n))]
  exact t

end SurfaceExit

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
