/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMeridian
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAfterReleasePhase

/-! # Physical conduction and displacement on arbitrary transverse weights -/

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
    {A G : Space → Space} {f : ℝ → ℝ} {h : ℝ}

/-- SI conduction vanishes almost everywhere off the closed source
collar at every time, including both endpoints. -/
theorem off (he : 0 < ε) {t : ℝ} (ht : t ∈ Icc 0 10) :
    ∀ᵐ z ∂volume, z ∉ MeteredRun.collar v (SI.light*Λ) (SI.light*13) →
      densitySI r t z = 0 := by
  have m : QuasiMeasurePreserving Spatial.back volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero light_pos.ne')
  rw [collar_scale]
  filter_upwards [m.ae (r.local_current ht)] with z hz g
  rw [density_restore r he,density,hz g,map_zero,smul_zero]

/-- Work on the physical vessel only for electric displacement. The
Maxwell field outside the vessel is never sampled by this definition. -/
def vesselE (t : ℝ) : Space → Space :=
  (Dilation.back (SI.light*Λ) ⁻¹' W).indicator (r.system.E t)

def flux (G : Space → Space) (t : ℝ) :=
  ε * ∫ z, ⟪vesselE r t z,scale (SI.light*Λ) G z⟫

private theorem eq_scaled (pl : 0 < Λ)
    (e : EqOn (scale Λ A) (scale Λ G) (carrier v Λ))
    {z : Space} {d : ℝ} (hd : d ≤ 23)
    (hz : z ∈ MeteredRun.collar v (SI.light*Λ) (SI.light*d)) :
    scale (SI.light*Λ) A z = scale (SI.light*Λ) G z := by
  rw [collar_scale] at hz
  have a : Spatial.back z ∈ carrier v Λ :=
    carrier_contains v pl (cthickening_mono hd _ hz)
  rw [scale_back,scale_back,e a]

theorem current_agrees (he : 0 < ε) (pl : 0 < Λ)
    (e : EqOn (scale Λ A) (scale Λ G) (carrier v Λ))
    {t : ℝ} (ht : t ∈ Icc 0 10) : currentSI r G t = currentSI r A t := by
  apply integral_congr_ae
  filter_upwards [off r he ht] with z hz
  by_cases a : z ∈ MeteredRun.collar v (SI.light*Λ) (SI.light*13)
  · rw [eq_scaled pl e (by norm_num : (13:ℝ) ≤ 23) a]
  rw [hz a,inner_zero_left,inner_zero_left]

theorem flux_agrees (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁) (pl : 0 < Λ)
    (supp : ∀ z ∉ W, A z = 0) (e : EqOn (scale Λ A) (scale Λ G) (carrier v Λ))
    {t : ℝ} (ht : t ∈ Icc 0 10) : flux r G t = polarizationSI r A t := by
  apply congrArg (ε * ·)
  apply integral_congr_ae
  filter_upwards [r.fields_off_collar w pl ht] with z hz
  by_cases a : z ∈ Dilation.back (SI.light*Λ) ⁻¹' W
  · rw [vesselE,indicator_of_mem a]
    by_cases b : z ∈ MeteredRun.collar v (SI.light*Λ) (SI.light*(t+13))
    · rw [eq_scaled pl e (by linarith [ht.2] : t+13 ≤ 23) b]
    rw [(hz a b).1,inner_zero_left,inner_zero_left]
  rw [vesselE,indicator_of_notMem a,inner_zero_left,scale,supp _ a,smul_zero,
    inner_zero_right]

/-- Signed conduction through a finite-width meridional section is the
negative of the displacement change. The section probes all material,
including outside the initial solid torus after release. -/
theorem meridian_balance (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (he : 0 < ε) (ready : Ready v W h Λ) (p : Profile h f)
    {t u : ℝ} (ht : t ∈ Icc 0 10) (hu : u ∈ Icc 0 10) :
    (∫ s in t..u, currentSI r (cut f) s) = flux r (cut f) t - flux r (cut f) u := by
  obtain ⟨A,supp,pr,e⟩ := ready.2 f p
  rw [flux_agrees r w ready.1 supp e ht,flux_agrees r w ready.1 supp e hu,
    ← physical_balance r w he ready.1 pr supp ht hu]
  apply intervalIntegral.integral_congr
  intro s hs
  exact current_agrees r he ready.1 e (uIcc_subset_Icc ht hu hs)

theorem meridian_displacement (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (he : 0 < ε) (ready : Ready v W h Λ) (p : Profile h f) :
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10),
      HasDerivAt (flux r (cut f)) (-currentSI r (cut f) t) t := by
  obtain ⟨A,supp,pr,e⟩ := ready.2 f p
  filter_upwards [physical_displacement r w he ready.1 pr supp,
    ae_restrict_mem measurableSet_Ioo] with t d ht
  rw [current_agrees r he ready.1 e (Ioo_subset_Icc_self ht)]
  apply d.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  exact flux_agrees r w ready.1 supp e (Ioo_subset_Icc_self hu)

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
