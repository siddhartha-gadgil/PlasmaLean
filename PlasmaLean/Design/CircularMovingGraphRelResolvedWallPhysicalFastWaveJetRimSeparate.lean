/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimBalance

/-! # One separating functional at all exposure ratios -/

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

open Onset.Exposure
namespace Spectral
open Discrepancy.Comparison
variable {X Y : ℝ → Species.Phase → ℝ} {T γ δ R : ℝ}
  {Z : ℝ → PhaseHilbert} {a : Spectrum}

namespace Strip
open Velocity LaunchStress Mollifier.Residual
open Spectrum (speedSq speedSq_nonneg speed_integrable quarter_speed trace_nonneg speed_trace
  base label label_formula multiplier finite)
variable {e : Space}
set_option maxHeartbeats 650000 in
theorem separate (r : Physical d L hi α K) (p : b.Q ≤ L)
    {A B : ℝ} (a : 0 ≤ A) (b₁ : 0 ≤ B) (n : ‖e‖ = 1) (pδ : 0 < δ)
    (f : Space) (sk : f = e ∨ rateRead d (Sensor.rim v w Λ δ) e = 0) :
    ∃ Φ : MaxwellGroup.State →L[ℝ] ℝ,
    (∀ Y, Sensor.probe (Sensor.rim v w Λ δ) e Y = 0 → Φ Y = 0) ∧
    ∀ u : Spectrum, u.Fixed → ∀ s ≥ (0:ℝ), ∀ t : ℝ,
      0 < Φ (instant u r s t + lift e f (offset d A B)) := by
  obtain ⟨o,y,j⟩ := plane_region v d.length
  obtain ⟨θ,z,k₀⟩ := inactive r p
  obtain ⟨η,q,l,m⟩ := Release.plane_gate b r (lt_min pδ z)
  obtain ⟨h,g,κ,v₀,k⟩ := Reciprocal.test_weights x A B a b₁ q.1 q.2
  obtain ⟨C,u,D,j₀,v₁⟩ := normal_margin d n
  obtain ⟨cj,kj,dj,zj⟩ := solenoidal_flow (d:=d) (κ/chargeUnit ε)
  have q₀ : f = e ∨ ∀ᵐ y, fraction w (expand Λ (outsideRegion v)) y ∈ Ioc 0 η →
      ⟪e,(κ/chargeUnit ε) • (J.state w Λ (S (w/Λ))).current y⟫ = 0 := by
    apply sk.imp_right
    intro h
    have t := mixed_kernel d (Sensor.rim v w Λ δ) e (σ:=0) ⟨le_rfl,zero_le_one⟩
      (by simp [h,Onset.Skew.blend])
    filter_upwards [(ae_restrict_iff' (Release.measurable_rim (d:=d) δ)).mp t] with y t m
    rw [real_inner_smul_right,t ⟨m.1,m.2.trans (l.trans (min_le_left ..))⟩,mul_zero]
  obtain ⟨Φ,g₀,a₀⟩ := separator w d.width _ o y j e f n v₀ (Release.row_smooth (d:=d) e)
    cj kj dj zj (show (0:ℝ) < 0.00025 by norm_num) u (lt_min j₀ q.1) (chargeUnit ε) q₀
  rw [Release.pRow_eq (d:=d)] at v₁
  refine ⟨Φ,?_,?_⟩
  · intro Y h
    have i : ∀ᵐ z ∂volume.restrict (Sensor.rim v w Λ δ), Sensor.direction e (Y z) = 0 := by
      have j := Sensor.probe_ae (Sensor.rim v w Λ δ) e Y
      rw [h] at j
      filter_upwards [j,Lp.coeFn_zero ℝ 2 (volume.restrict (Sensor.rim v w Λ δ))] with z j k
      exact j.symm.trans k
    apply g₀
    filter_upwards [(ae_restrict_iff' (Release.measurable_rim (d:=d) δ)).mp i] with z i m
    exact i ⟨m.1,m.2.trans (l.trans (min_le_left ..))⟩
  intro U b s w₀ t
  refine a₀ _ _ (corrected_smooth d U w₀ t e) ?_
    (balance A B r p b w₀ t (fun x s u =>
      (k₀ x s u).mono fun _ h z => h (z.trans (l.trans (min_le_right ..)))) k e f n m)
  intro z p
  obtain ⟨i,j,r⟩ := v₁ U s w₀ t z (p.trans (min_le_left ..))
  have f := (Mollifier.range d.width (expand Λ (outsideRegion v)) z).1
  have y := p.trans (min_le_right ..)
  exact ⟨i,j,weighted_row f y v₀ i j r (fun x => (k _ ⟨x,y⟩).2)⟩

end Strip
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
