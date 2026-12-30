/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceDetect

/-! # A vanishing projection on a cold rim implies a sharp jump constraint -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Sensor
variable {e p : Space} {R : ℝ}

theorem projection_point (h : Perpendicular d (rim v w Λ δ) e)
    (a : fraction w (expand Λ (outsideRegion v)) p ∈ Ioo 0 δ) :
    ⟪e,(J.state w Λ (S (w/Λ))).current p⟫ = 0 := by
  let D := fraction w (expand Λ (outsideRegion v)) ⁻¹' Ioo 0 δ
  obtain ⟨_,_,k⟩ := plane_region v d.length
  have o : IsOpen D := isOpen_Ioo.preimage (smooth_fraction k d.width).continuous
  have s : D ⊆ rim v w Λ δ := preimage_mono Ioo_subset_Ioc_self
  have l : (fun z => ⟪e,(J.state w Λ (S (w/Λ))).current z⟫) =ᵐ[volume.restrict D] 0 :=
    ae_restrict_of_ae_restrict_of_subset s h
  exact Measure.eqOn_of_ae_eq l (continuous_const.inner (current_continuous d)).continuousOn
    continuousOn_const (by rw [o.interior_eq]; exact subset_closure) (show p ∈ D from a)

theorem projection_reference (h : Perpendicular d (rim v w Λ δ) e)
    (a : fraction (w/Λ) (outsideRegion v) p ∈ Ioo 0 δ) :
    ⟪e,sheetCurrent (w/Λ) (sheets v) u.weight p⟫ = 0 := by
  have t := fraction_expand d.length (w/Λ) v.v.dom.oo.measurableSet (Λ • p)
  have j := current_expand d.length (w/Λ) (sheets v) u.measurable (Λ • p)
  rw [mul_div_cancel₀ _ d.length.ne',inv_smul_smul₀ d.length.ne'] at t j
  have q := projection_point h (p:=Λ • p) (by rw [t]; exact a)
  change ⟪e,sheetCurrent w (Mollifier.surface Λ (sheets v))
    (fun y => u.weight (Λ⁻¹ • y)) (Λ • p)⟫ = 0 at q
  rw [j,real_inner_smul_right] at q
  exact (mul_eq_zero.mp q).resolve_left (inv_ne_zero d.length.ne')

/-- The physical band can be arbitrarily dilute, independently of the
ratio of the smoothing radius to the rolling radius. -/
theorem sharp_projection (o : Rolling (outsideRegion v) R) (m : w/Λ < R)
    (b : 0 < δ) (h : Perpendicular d (rim v w Λ δ) e)
    (q : p ∈ frontier (outsideRegion v)) : ⟪e,u.weight p⟫ = 0 := by
  have a := div_pos d.width d.length
  by_contra n
  rcases lt_or_gt_of_ne n with i|i
  · have j : 0 < ⟪-e,u.weight p⟫ := by rw [inner_neg_left]; exact neg_pos.mpr i
    obtain ⟨y,k,l⟩ := sharp_sign u q o a m b j
    exact l (by rw [inner_neg_left,projection_reference h k,neg_zero])
  obtain ⟨y,k,l⟩ := sharp_sign u q o a m b i
  exact l (projection_reference h k)

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
