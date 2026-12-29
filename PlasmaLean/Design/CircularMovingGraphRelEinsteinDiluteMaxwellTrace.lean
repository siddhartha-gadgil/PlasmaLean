/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteMaxwellMagnetic

/-! # Covariance of the field and six-species source representatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace DiluteMaxwell

open Bath.Burn.Rel.Einstein Grey

open Fields.QSRank Discrepancy.Rays.Maxwell
open scoped Interval

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {pr : Rel.Kernel.Preparation} {a c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone pr c 1} {y : Rel.Kernel.Zone pr c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open MeteredRun
open MaxwellGroup Discrepancy.Rays.Maxwell.Actual


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

def span (a : ℝ) := a^2 * SI.light

theorem span_pos (ha : 0 < a) : 0 < span a := mul_pos (by positivity) light_pos

theorem recover (ha : 0 < a) (z : Space) :
    (a^2)⁻¹ • (span a • z) = SI.light • z := by
  rw [span,smul_smul,inv_mul_cancel_left₀ (by positivity)]

theorem recover_back (ha : 0 < a) (Λ : ℝ) (z : Space) :
    Dilation.back (SI.light*Λ) ((a^2)⁻¹ • (span a • z)) = Dilation.back Λ z := by
  rw [recover ha,← CompleteRun.scale_back,Spatial.back,inv_smul_smul₀ light_pos.ne']

theorem inside (ha : 0 < a) (z : Space) :
    span a • z ∈ vessel a Λ W ↔ z ∈ Dilation.back Λ ⁻¹' W := by
  change Dilation.back (SI.light*Λ) ((a^2)⁻¹ • (span a • z)) ∈ W ↔ _
  rw [recover_back ha]
  rfl

theorem vessel_open (op : IsOpen W) : IsOpen (vessel a Λ W) :=
  (op.preimage (show Continuous (Dilation.back (SI.light*Λ)) by
    unfold Dilation.back; fun_prop)).preimage (by unfold Dilation.back; fun_prop)

def basisE (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol) (t : ℝ) (z : Space) :=
  readE (wave r t z)

def basisB (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol) (t : ℝ) (z : Space) :=
  readB (wave r t z) + H (Dilation.back Λ z)

theorem fields_at (ha : 0 < a) (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ z, z ∈ Dilation.back Λ ⁻¹' W →
      electric a r (a^2*t) (span a • z) = (electricUnit ε/a^2) • basisE r t z ∧
      magnetic a r (a^2*t) (span a • z) = (magneticUnit ε/a^2) • basisB r t z := by
  have g := Measure.quasiMeasurePreserving_smul (volume : Measure Space) light_pos.ne'
  filter_upwards [g.ae (r.certified.fields _ ht)] with z hz h
  have e : Dilation.back (SI.light*Λ) (SI.light • z) = Dilation.back Λ z := by
    rw [← CompleteRun.scale_back,Spatial.back,inv_smul_smul₀ light_pos.ne']
  obtain ⟨u,v⟩ := hz (by rw [e]; exact h)
  simp only [electric,magnetic,rescale,mul_div_cancel_left₀ _ (show a^2 ≠ 0 by positivity),
    recover ha,u,v,e,Spatial.back,inv_smul_smul₀ light_pos.ne',basisE,basisB,wave,smul_smul]
  rw [mul_comm ((a^2)⁻¹),mul_comm ((a^2)⁻¹),← div_eq_mul_inv,← div_eq_mul_inv]
  exact ⟨rfl,rfl⟩

theorem current_at (ha : 0 < a) (he : 0 < ε)
    (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol) (t : ℝ) (z : Space) :
    current a r (a^2*t) (span a • z) = (ε*(electricUnit ε/a^2)) • Conduction.density r t z := by
  rw [current,rescale,mul_div_cancel_left₀ _ (by positivity),recover ha,
    Conduction.density_restore r he,Spatial.back,inv_smul_smul₀ light_pos.ne',smul_smul]
  congr 1
  ring

theorem source_at (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), ∀ᵐ z,
      -readE ((-r.run.J t : MaxwellGroup.State) z) = Conduction.density r t z ∧
      readB ((-r.run.J t : MaxwellGroup.State) z) = 0 := by
  filter_upwards [r.traces.slices,r.run.whole.current] with t tr src
  filter_upwards [tr,src,Lp.coeFn_neg (r.run.J t)] with z hz h n
  rw [n,Pi.neg_apply,h,map_neg,map_neg,source_pure,neg_zero,neg_neg,Conduction.density,hz]
  exact ⟨rfl,rfl⟩

end DiluteMaxwell
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
