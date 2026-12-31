/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRevenueWindow

/-! # A uniform estimate for every spatial cut -/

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

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}

def responseCost (b : Family J x (Spatial.chargeUnit ε) M 10)
    (Λ L : ℝ) (C : ℝ≥0) :=
  Real.sqrt (volume.real (window b Λ) * ((C:ℝ) ^ 2 * Species.μ.real (allSlots L)))

theorem Near.signal {r : Physical d L hi α K} (n : Near r Y t η)
    (h : Chamber d L hi) (j : Isotropic d L hi Y)
    (g : Radials b y L hi) (mw : MeasurableSet W) (ht : t ∈ Icc 0 10)
    (i : Blind G) (l : LipschitzWith C G) (v₀ : G 0 = 0)
    (s : U ⊆ (expand Λ W)ᶜ) :
    |(∫ z in U, G (r.cells t z)) - ∫ z in U, G (sharpCells x y Λ t z)| ≤
      responseCost b Λ L C * η := by
  let E := U ∩ window b Λ
  have f : volume E ≠ ⊤ :=
    ne_top_of_le_ne_top (window_finite b d.length) (measure_mono inter_subset_right)
  have sm : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact f.lt_top⟩
  have p := n.error h j g mw ht i l v₀ (show E ⊆ _ from inter_subset_left.trans s)
  have a := p.mem.integrable (by norm_num)
  have k : IntegrableOn (fun z => G (sharpCells x y Λ t z)) E :=
    (Sharp.integrable x y G t d.length v₀).integrableOn
  have b' : IntegrableOn (fun z => G (r.cells t z)) E := by
    refine (a.add k).congr ?_
    filter_upwards with z
    exact sub_add_cancel _ _
  rw [trim_actual r U t v₀, trim_reference b y U t v₀,
    ← integral_sub b' k, ← Real.norm_eq_abs]
  refine (p.total f).trans ?_
  unfold responseCost
  conv_rhs => rw [← Real.sqrt_sq n.choose_spec.1.nonneg,← Real.sqrt_mul (by positivity)]
  simp only [mul_assoc]
  have v := window_finite b d.length
  have q := measureReal_mono (show E ⊆ window b Λ from inter_subset_right) v
  gcongr

end Fast.Charged

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
