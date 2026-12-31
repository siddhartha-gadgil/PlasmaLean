/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetSkew
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceMeasure

/-! # Every physical polarization has a uniform positive quartic coefficient -/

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

set_option maxHeartbeats 600000 in
theorem skew_nonzero (r : Physical d L hi α K) (p : b.Q ≤ L)
    (d' : 0 < δ) (n : ‖e‖ = 1) (hp : rateRead d (Sensor.rim v w Λ δ) e = 0)
    (f : Space) (i : σ ∈ Icc (0:ℝ) 1) :
    staticRead r (Sensor.rim v w Λ δ) e +
      Onset.Skew.blend σ (rateRead d (Sensor.rim v w Λ δ) f) ≠ 0 := by
  intro hz
  obtain ⟨o,y,j⟩ := plane_region v d.length
  obtain ⟨η,q,l,m⟩ := plane_gate b r d'
  obtain ⟨h,g,κ,a,k⟩ := Reciprocal.test_weights x σ (1-σ) i.1 (sub_nonneg.mpr i.2) q.1 q.2
  obtain ⟨C,u,A,i,D,b,v₁⟩ := vacuum_stress (d:=d) n
  obtain ⟨cj,kj,dj,zj⟩ := solenoidal_flow (d:=d) (κ/chargeUnit ε)
  rw [pRow_eq (d:=d)] at v₁
  have eq := skew_balance e r p k f m l hp hz
  refine exclude_skew w d.width _ o y j e f n a (row_smooth (d:=d) e) (stress_smooth (d:=d) e)
    cj kj dj zj i u (lt_min b q.1) ?_ eq
  intro z h
  obtain ⟨r,s,t⟩ := v₁ z (h.trans (min_le_left _ _))
  have g := (Mollifier.range d.width (expand Λ (outsideRegion v)) z).1
  have b := h.trans (min_le_right _ _)
  exact ⟨r,s,weighted_row g b a r s t (fun x => (k _ ⟨x,b⟩).2)⟩

theorem separated (r : Physical d L hi α K) (p : b.Q ≤ L)
    (a : 0 < δ) :
    Onset.Skew.Separated (staticRead r (Sensor.rim v w Λ δ)) (rateRead d (Sensor.rim v w Λ δ)) := by
  refine ⟨?_,fun f _ i h => pair_pure d _ f i h,fun e n h f _ i =>
    skew_nonzero e r p a n h f i⟩
  intro e n s j t k
  rw [affine_probe]
  exact probe_strict e r p a n j k

/-- For a direction with nonzero projected current the directional
coefficient also grows quadratically in the summed active rates. -/
theorem weighted_floor (r : Physical d L hi α K) (p : b.Q ≤ L)
    (a : 0 < δ) :
    let D := Sensor.rim v w Λ δ
    ∃ m > (0:ℝ), ∀ e : Space, ‖e‖ = 1 → ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
      m*(1+(s+t)*‖rateRead d D e‖)^2 ≤ Sensor.price D e (coefficient r s t) := by
  intro D
  obtain ⟨m,q,h⟩ := Onset.Skew.floor (separated r p a)
  let K := pressureUnit * SI.light^3
  have j : 0 < K := by norm_num [K,pressureUnit,Fusion.keV,SI.light]
  refine ⟨K*m^2/8,by positivity,?_⟩
  intro e n s i t l
  have k := h e n s i t l
  rw [affine_probe] at k
  calc
    _ = K * (m*(1+(s+t)*‖rateRead d D e‖))^2 / 8 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) k _) j.le) (by norm_num)

/-- One positive lower bound precedes every nonnegative rate vector,
every physical solution and all polarizations on every detector containing
the prescribed cold rim. The spatial resolution and device remain fixed. -/
theorem common_floor (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L) (h : 0 < δ) :
    ∃ m > (0:ℝ), ∀ {α : Fin 6 → ℝ} {K : ℝ} (r : Physical d L hi α K),
    ∀ D : Set Space, Sensor.rim v w Λ δ ⊆ D →
      ∀ e : Space, ‖e‖ = 1 → ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
      m ≤ Sensor.price D e (coefficient r s t) := by
  obtain ⟨m,q,g⟩ := weighted_floor r₀ p h
  refine ⟨m,q,?_⟩
  intro α K r D j e n s i t l
  refine le_trans ?_ (Sensor.price_mono j e _)
  rw [coefficient,baseline_unique r₀ r]
  exact le_trans (le_mul_of_one_le_right q.le
    (one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg (add_nonneg i l) (norm_nonneg _)))))
    (g e n s i t l)

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
