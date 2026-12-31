/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumSeparator
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumBalance

/-! # A fixed sign test for the full family of instantaneous responses -/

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

open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
open Bath (Turn)
variable {i : Fin 6} {p : Space} {f : Space → ℝ} {H : Species.Phase → ℝ}
variable {e : Space} {η : ℝ}


set_option maxHeartbeats 650000 in
theorem separate (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    {A B : ℝ} (a : 0 ≤ A) (b₁ : 0 ≤ B) (n : ‖e‖ = 1) (pδ : 0 < δ) :
    ∃ Φ : MaxwellGroup.State →L[ℝ] ℝ,
    (∀ Y, Sensor.probe (Sensor.rim v w Λ δ) e Y = 0 → Φ Y = 0) ∧
    ∀ u : Spectrum, u.Fixed → ∀ s ≥ (0:ℝ), ∀ t : ℝ,
      0 < Φ (u.instant dc s t + shift dc A B) := by
  obtain ⟨o,y,j⟩ := plane_region v dc.length
  obtain ⟨θ,z,k₀⟩ := cold_all b
  obtain ⟨η,q,l,m⟩ := plane_gate b dc (lt_min pδ z)
  obtain ⟨h,g,κ,v₀,k⟩ := Reciprocal.test_weights x A B a b₁ q.1 q.2
  obtain ⟨C,u,D,j₀,v₁⟩ := margin dc n
  obtain ⟨cj,kj,dj,zj⟩ := launch_current (d:=dc) (κ/chargeUnit ε)
  obtain ⟨Φ,g₀,a₀⟩ := separator w dc.width _ o y j e n v₀ (row_smooth (d:=dc) e)
    cj kj dj zj (show (0:ℝ) < 0.00025 by norm_num) u (lt_min j₀ q.1) (chargeUnit ε)
  rw [pRow_eq dc] at v₁
  refine ⟨Φ,?_,?_⟩
  · intro Y h
    have i : ∀ᵐ z ∂volume.restrict (Sensor.rim v w Λ δ), Sensor.direction e (Y z) = 0 := by
      have j := Sensor.probe_ae (Sensor.rim v w Λ δ) e Y
      rw [h] at j
      filter_upwards [j,Lp.coeFn_zero ℝ 2 (volume.restrict (Sensor.rim v w Λ δ))] with z j k
      exact j.symm.trans k
    apply g₀
    filter_upwards [(ae_restrict_iff' (Sensor.measurable_rim (d:=dc) δ)).mp i] with z i m
    exact i ⟨m.1,m.2.trans (l.trans (min_le_left ..))⟩
  intro U b s w₀ t
  refine a₀ _ _ (U.corrected_smooth dc w₀ t e) ?_
    (balance A B r p b w₀ t ((k₀ dc).mono (l.trans (min_le_right ..))) k e m)
  intro z p
  obtain ⟨i,j,r⟩ := v₁ U s w₀ t z (p.trans (min_le_left ..))
  have f := (Mollifier.range dc.width (expand Λ (outsideRegion v)) z).1
  have y := p.trans (min_le_right ..)
  exact ⟨i,j,weighted_row f y v₀ i j r (fun x => (k _ ⟨x,y⟩).2)⟩

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
