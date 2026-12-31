/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetHelium

/-! # The fast-helium source vanishes in the cold strip -/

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
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open LaunchStress Mollifier.Residual

open Onset.Sensor Onset.Skew
variable {δ σ κ : ℝ} {h g : ℝ → ℝ} (D : Set Space) (e : Space)


open Onset.Exposure

def Cold (r : Physical d L hi α K) (δ : ℝ) : Prop :=
  ∀ᵐ z, fraction w (expand Λ (outsideRegion v)) z ≤ δ →
    ∀ᵐ y ∂Species.μ, launchReaction r (z,y) = 0

theorem cold_kernel (r : Physical d L hi α K) (p : Cold r δ)
    (m : MeasurableSet D) (u : D ⊆ Sensor.rim v w Λ δ) (s t : ℝ) :
    Sensor.probe D e ((heliumSpectrum s).kernel (chargeUnit ε) L t (pack (driver r))) =
    Sensor.probe D e ((heliumSpectrum 0).kernel (chargeUnit ε) L t (pack (driver r))) := by
  let P := fun s => (heliumSpectrum s).mask t
  let Y := pack (driver r)
  have f (s : ℝ) : (heliumSpectrum s).kernel (chargeUnit ε) L t Y =
      Exposure.read (chargeUnit ε) L ((heliumSpectrum s).multiplier t) Y := (P s).read _ _ _
  apply Lp.ext
  filter_upwards [Sensor.probe_ae D e ((heliumSpectrum s).kernel (chargeUnit ε) L t Y),
    Sensor.probe_ae D e ((heliumSpectrum 0).kernel (chargeUnit ε) L t Y),
    ae_restrict_of_ae (toCurrent_eq (chargeUnit ε) L ((P s).mem Y)),
    ae_restrict_of_ae (toCurrent_eq (chargeUnit ε) L ((P 0).mem Y)),
    ae_restrict_of_ae (Measure.ae_ae_of_ae_prod (pack_ae (driver_mem r))),
    ae_restrict_of_ae p,ae_restrict_mem m] with z a b k l y w₁ j
  have h : currentPart (chargeUnit ε) L
      (fun g => (heliumSpectrum s).multiplier t g.2 * Y g) z =
      currentPart (chargeUnit ε) L (fun g => (heliumSpectrum 0).multiplier t g.2 * Y g) z := by
    unfold currentPart
    apply integral_congr_ae
    filter_upwards [w₁ (u j).2,y] with v l a
    by_cases i : v.1 = 4
    · have z₀ : Y (z,v) = 0 := by
        rw [show Y = _ from rfl,a,driver,Pi.sub_apply,l]
        rcases v with ⟨f,q⟩
        change f = 4 at i
        subst f
        have w : Angular.slot (launch x (chargeUnit ε) (J.state w Λ (S (w/Λ)))) 4 = 0 := rfl
        rw [Angular.advect,Angular.derivative,show (z,(4:Fin 6),q).2.1 = 4 from rfl,
          w,fderiv_zero]
        exact sub_zero 0
      simp only [z₀,mul_zero]
    simp [heliumSpectrum,Spectrum.multiplier,Spectrum.finite,i]
  rw [a,b,f,f,Exposure.read,Exposure.read,k,l,h]

theorem cold_term (r : Physical d L hi α K) (p : Cold r δ)
    (m : MeasurableSet D) (u : D ⊆ Sensor.rim v w Λ δ) (s : ℝ) :
    Sensor.probe D e (fastHelium r s) = Sensor.probe D e (jet r 0 0) := by
  let Y := fun _ : ℝ => pack (driver r)
  have g (a : Spectrum) (z : ℝ) :
      IntegrableOn (fun t => a.kernel (chargeUnit ε) L (z-t) (Y t)) (Ioc 0 z) :=
    Spectrum.integrable _ _ continuousOn_const
  have h (a : Spectrum) :
      IntegrableOn (a.applyTo (chargeUnit ε) L Y) (Ioc 0 1) :=
    ((Spectral.slope_cont _ _ _ continuousOn_const).mono
      Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← fastHelium_zero r,fastHelium,fastHelium,Spectral.term,Spectral.term,map_neg,map_neg,
    ← (Sensor.probe D e).integral_comp_comm (h _),
    ← (Sensor.probe D e).integral_comp_comm (h _)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc (fun t _ => ?_)
  rw [Spectrum.applyTo,Spectrum.applyTo,← (Sensor.probe D e).integral_comp_comm (g _ _),
    ← (Sensor.probe D e).integral_comp_comm (g _ _)]
  exact setIntegral_congr_fun measurableSet_Ioc fun z _ => cold_kernel D e r p m u s (t-z)

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
