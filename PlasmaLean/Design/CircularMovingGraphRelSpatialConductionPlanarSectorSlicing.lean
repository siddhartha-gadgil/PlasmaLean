/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorHalf

/-! # Mean SI current across all angular meridional half-planes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}


variable {amp scale budget : ℕ → ℝ} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}


open Forms Vacuum Design.RationalStellarator Rotation
open scoped NNReal
open PhaseData Fields.QSRank CurvedFace CoilControl.SmoothBoundary
variable {ρ : ℝ} {A B J : Space → Space}

namespace Meridian
open Cuts

variable (m : BodyMask w)
    (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle w.W C Λ tol)

theorem densitySI_meas (pe : 0 < ε) : Measurable (Function.uncurry (densitySI r)) := by
  have b : Measurable (fun p : ℝ × Space => (p.1,Spatial.back p.2)) := by
    unfold Spatial.back
    fun_prop
  change Measurable (fun p : ℝ × Space => densitySI r p.1 p.2)
  simp_rw [density_restore r pe]
  exact (measurable_const (a := ε * electricUnit ε)).smul ((density_meas r).comp b)

theorem supported (pe : 0 < ε) (pl : 0 < Λ)
    (k : EqOn (Conduction.scale Λ m.meanField) (Conduction.scale Λ angularUnit) (carrier w.v Λ))
    {t : ℝ} (ht : t ∈ Icc 0 10) :
    weighted (densitySI r t) =ᵐ[volume] fun z =>
      ⟪densitySI r t z,Conduction.scale (SI.light*Λ) m.meanField z⟫ := by
  have q : QuasiMeasurePreserving Spatial.back volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero light_pos.ne')
  filter_upwards [q.ae (density_off r ht)] with z h
  rw [weighted,density_restore r pe,← scale_unit (mul_pos light_pos pl),scale_back,scale_back]
  by_cases v : Spatial.back z ∈ MeteredRun.collar w.v Λ 13
  · have sub : MeteredRun.collar w.v Λ 13 ⊆ carrier w.v Λ :=
      (cthickening_mono (by norm_num : (13:ℝ) ≤ 23) _).trans (carrier_contains w.v pl)
    rw [k (sub v)]
  rw [h v,smul_zero,inner_zero_left,inner_zero_left]

def envelope (m : BodyMask w) (ε N L Λ : ℝ) (par : Parameters) (z : Space) :=
  (‖ε * electricUnit ε‖ * densityCap ε par N L) *
    ‖Conduction.scale (SI.light*Λ) m.meanField z‖

theorem envelope_int (pl : 0 < Λ) : Integrable (envelope m ε N L Λ par) := by
  have reg := scale_regular m.mean_reference.regular (SI.light*Λ)
  have k := scale_compact m.mean_reference.compact (mul_pos light_pos pl)
  exact (reg.continuous.integrable_of_hasCompactSupport k).norm.const_mul _

theorem pointwise_bound (pe : 0 < ε) (pl : 0 < Λ)
    (k : EqOn (Conduction.scale Λ m.meanField) (Conduction.scale Λ angularUnit) (carrier w.v Λ))
    {t : ℝ} (ht : t ∈ Icc 0 10) :
    Integrable (weighted (densitySI r t)) ∧
    ∀ᵐ z ∂volume, ‖weighted (densitySI r t) z‖ ≤ envelope m ε N L Λ par z := by
  have e := supported m r pe pl k ht
  have u : ∀ᵐ z ∂volume, ‖weighted (densitySI r t) z‖ ≤ envelope m ε N L Λ par z := by
    filter_upwards [e] with z h
    rw [h,envelope,density_restore r pe]
    apply (norm_inner_le_norm _ _).trans
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (density_le r _ _) (norm_nonneg _)) (norm_nonneg _)
  refine ⟨(envelope_int m pl).mono' ?_ u,u⟩
  have b : Measurable (densitySI r t) :=
    (densitySI_meas r pe).comp (measurable_const.prodMk measurable_id)
  refine AEStronglyMeasurable.congr ?_ e.symm
  have i := (scale_regular m.mean_reference.regular (SI.light*Λ)).continuous.measurable
  exact (continuous_inner.measurable.comp (b.prodMk i)).aestronglyMeasurable

/-- Every time slice of the kinetic current is an angular mean of the
actual half-plane sections in amperes, with the radial Jacobian canceled.
No current is counted from the artificial cutoff in the detector. -/
theorem mean_SI (pe : 0 < ε) (pl : 0 < Λ)
    (k : EqOn (Conduction.scale Λ m.meanField) (Conduction.scale Λ angularUnit) (carrier w.v Λ))
    {t : ℝ} (ht : t ∈ Icc 0 10) :
    IntegrableOn (sectionCurrent (densitySI r t)) angles ∧
    currentSI r m.meanField t =
      (2*π)⁻¹ * ∫ θ in angles, sectionCurrent (densitySI r t) θ := by
  rw [currentSI,←integral_congr_ae (supported m r pe pl k ht)]
  exact exact_mean (pointwise_bound m r pe pl k ht).1

end Meridian

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
