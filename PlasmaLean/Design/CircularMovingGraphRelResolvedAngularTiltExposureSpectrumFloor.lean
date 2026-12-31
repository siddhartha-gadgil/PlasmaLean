/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumSmallFloor
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumLargeFloor

/-! # Two-sided signal bounds through all scattering regimes -/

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


namespace Exposure
namespace Spectrum

open Onset.Relaxation Sensor
variable {m : ℝ → ℝ} {C : ℝ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H} {Y : ℝ → ℝ} {G η : ℝ}
variable {β₀ : Fin 6 → ℝ}
    {d₀ : BalancedPulse b W S w Λ L F hi (fun i z => β₀ i/z^3)}

/-- The readout sees at least one full polarization throughout the given band. -/
def ReadsBand (P : MaxwellGroup.State →L[ℝ] H) (D : Set Space) :=
  ∃ e : Space, ‖e‖ = 1 ∧ ∀ X, ‖Sensor.probe D e X‖ ≤ ‖P X‖

theorem contains_total (D : Set Space) : ReadsBand project D :=
  ⟨Layer.axis 0,Layer.unit_axis _,probe_bound _ _ (Layer.unit_axis _)⟩

theorem contains_probe {U : Set Space} (j : U ⊆ D) {e : Space} (n : ‖e‖ = 1) :
    ReadsBand (Sensor.probe D e) U :=
  ⟨e,n,probe_mono j e⟩

theorem model_floor (r₀ : Measurement d₀) (p₀ : ∀ i, 0 ≤ β₀ i) (h : Polarized d₀ m C)
    (o : 0 < δ) :
    ∃ r > (0:ℝ), ∃ σ ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ t ∈ Ioc (0:ℝ) σ, ∀ e : Space, ‖e‖ = 1 →
      r * scale α t ≤ ‖Sensor.probe (rim v w Λ δ) e (model d₀ α t)‖ := by
  obtain ⟨r,i,R,j,k⟩ := large_floor d₀ h o
  obtain ⟨T,l,b⟩ := small_floor r₀ p₀ R o
  have p := zero_lt_one.trans_le j
  refine ⟨min r (T/R),lt_min i (div_pos l.1 p),
    min T R⁻¹,⟨lt_min l.1 (inv_pos.mpr p),(min_le_left ..).trans l.2⟩,?_⟩
  intro α a t u e n
  rcases le_total R (α 0+α 2) with y|y
  · exact (mul_le_mul_of_nonneg_right (min_le_left ..) (scale_pos α t).le).trans
      (k α a y t (Ioc_subset_Ioc_right (min_le_right ..) u) e n)
  have m := b α a ((le_add_of_nonneg_right (a 2)).trans y)
    ((le_add_of_nonneg_left (a 0)).trans y) t (Ioc_subset_Ioc_right (min_le_left ..) u) e n
  have q : scale α t ≤ R := max_le j ((min_le_left ..).trans y)
  exact (mul_le_mul (min_le_right ..) q (scale_pos ..).le
    (div_pos l.1 p).le).trans ((div_mul_cancel₀ _ p.ne').le.trans m)

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
