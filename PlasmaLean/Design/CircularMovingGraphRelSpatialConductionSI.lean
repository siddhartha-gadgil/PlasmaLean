/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionBalance

/-! # SI units for physical current and displacement through a cut -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    {A : Space → Space}

/-- All six species contribute with their physical charges (zero for
the neutron), physical number scale and physical relativistic speed.
The result has units A/m². -/
def densitySI (t : ℝ) (z : Space) : Space :=
  ∫ p : Species.Momentum,
    (10^20 * Operation.restore r.cells t z p * charges 1.602176634e-19 p.1) •
      (SI.light • Average.V (masses p.1) p.2) ∂Species.μ

theorem physical_charge (he : 0 < ε) (i : Fin 6) :
    ε * electricUnit ε * charges (chargeUnit ε) i =
      10^20 * charges 1.602176634e-19 i * SI.light := by
  have a := (units he).2.2
  have b : ε * electricUnit ε * chargeUnit ε =
      10^20 * 1.602176634e-19 * SI.light := by
    rw [div_eq_div_iff light_pos.ne' he.ne'] at a
    linarith
  fin_cases i <;> simp [charges] <;> linarith

theorem density_restore (he : 0 < ε) (t : ℝ) (z : Space) :
    densitySI r t z = (ε * electricUnit ε) • density r t (Spatial.back z) := by
  unfold densitySI density Discrepancy.Exterior.cellFlow
  rw [← readE.integral_comp_comm (Discrepancy.Exterior.flow_int masses_pos _ _),
    ← integral_smul]
  have read (v : Space) : readE (Species.electric v) = v := by
    ext i
    fin_cases i <;> rfl
  apply integral_congr_ae
  filter_upwards with p
  simp only [Operation.restore,Spatial.back,Species.weight,map_smul,read,smul_smul]
  congr 1
  linear_combination -(r.cells t (SI.light⁻¹ • z) p) * physical_charge he p.1

/-- A spatial one-form scales contravariantly with the length. -/
def scale (d : ℝ) (A : Space → Space) (z : Space) : Space :=
  d⁻¹ • A (Dilation.back d z)

theorem scale_back (Λ : ℝ) (A : Space → Space) (z : Space) :
    scale (SI.light*Λ) A z = SI.light⁻¹ • scale Λ A (Spatial.back z) := by
  rw [scale,scale,CompleteRun.scale_back,smul_smul,mul_inv]

private theorem restore_integral (F : Space → ℝ) :
    (∫ z, F (Spatial.back z)) = SI.light^3 * ∫ z, F z := by
  unfold Spatial.back
  rw [Measure.integral_comp_inv_smul_of_nonneg volume F light_pos.le,smul_eq_mul]
  simp [Space]

/-- Cross-sectional current measured by the physical cut, in amperes. -/
def currentSI (A : Space → Space) (t : ℝ) :=
  ∫ z, ⟪densitySI r t z,scale (SI.light*Λ) A z⟫

/-- Electric displacement paired with the same physical cut, in coulombs. -/
def polarizationSI (A : Space → Space) (t : ℝ) :=
  ε * ∫ z, ⟪r.system.E t z,scale (SI.light*Λ) A z⟫

def currentFactor (ε : ℝ) := ε * electricUnit ε * SI.light^2

theorem current_restore (he : 0 < ε) (A : Space → Space) (t : ℝ) :
    currentSI r A t = currentFactor ε * current r (scale Λ A) t := by
  unfold currentSI current currentFactor
  simp_rw [density_restore r he,scale_back,real_inner_smul_left,real_inner_smul_right,
    integral_const_mul]
  rw [restore_integral (fun z => ⟪density r t z,scale Λ A z⟫)]
  have hl := light_pos
  field_simp

theorem polarization_restore (supp : ∀ z ∉ W, A z = 0)
    {t : ℝ} (ht : t ∈ Icc 0 10) :
    polarizationSI r A t = currentFactor ε * polarization r (scale Λ A) t := by
  let F (z : Space) :=
    ⟪readE (forced (r.run.run 0).u₀ (fun s => -r.run.J s) t z),scale Λ A z⟫
  have e : (fun z => ⟪r.system.E t z,scale (SI.light*Λ) A z⟫) =ᵐ[volume]
      fun z => electricUnit ε * (SI.light⁻¹ * F (Spatial.back z)) := by
    filter_upwards [r.certified.fields t ht] with z hz
    rw [scale_back]
    by_cases hw : Dilation.back (SI.light*Λ) z ∈ W
    · rw [(hz hw).1,real_inner_smul_left,real_inner_smul_right]
    simp [F,scale,CompleteRun.scale_back,supp _ hw]
  rw [polarizationSI,integral_congr_ae e,integral_const_mul,integral_const_mul,restore_integral]
  change _ = currentFactor ε * ∫ z, F z
  unfold currentFactor
  have hl := light_pos
  field_simp

theorem currentSI_integrable (he : 0 < ε) (h : Probe v Λ (scale Λ A)) :
    IntegrableOn (currentSI r A) (Ioc 0 10) := by
  rw [funext (current_restore r he A)]
  exact Integrable.const_mul (current_integrable r h) _

theorem physical_balance (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (he : 0 < ε) (pl : 0 < Λ) (h : Probe v Λ (scale Λ A))
    (supp : ∀ z ∉ W, A z = 0) {t u : ℝ} (ht : t ∈ Icc 0 10) (hu : u ∈ Icc 0 10) :
    (∫ s in t..u, currentSI r A s) = polarizationSI r A t - polarizationSI r A u := by
  rw [funext (current_restore r he A),intervalIntegral.integral_const_mul,
    between r w pl h ht hu,polarization_restore r supp ht,polarization_restore r supp hu,
    mul_sub]

theorem physical_displacement (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (he : 0 < ε) (pl : 0 < Λ) (h : Probe v Λ (scale Λ A)) (supp : ∀ z ∉ W, A z = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10),
      HasDerivAt (polarizationSI r A) (-currentSI r A t) t := by
  filter_upwards [displacement r w pl h,ae_restrict_mem measurableSet_Ioo] with t d ht
  rw [current_restore r he,← mul_neg]
  apply (d.const_mul (currentFactor ε)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  exact polarization_restore r supp (Ioo_subset_Icc_self hu)

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
