/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimExtended

/-! # All-rate SI energy floors at fixed geometry -/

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


theorem extended_weighted (r : Physical d L hi α K) (p : b.Q ≤ L) (q : 0 < δ) :
    let D := Sensor.rim v w Λ δ
    ∃ m > (0:ℝ), ∀ X Y : ℝ≥0∞, ∀ e : Space, ‖e‖ = 1 → ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
      m*(1+(s+t)*‖rateRead d D e‖)^2 ≤
        Sensor.price D e ((-2:ℝ) • extendedJet r s t X Y) := by
  intro D
  obtain ⟨m,j,u⟩ := extended_floor r p q
  let K := pressureUnit * SI.light^3
  have k : 0 < K := by norm_num [K,pressureUnit,Fusion.keV,SI.light]
  refine ⟨K*m^2/2,by positivity,?_⟩
  intro X Y e n s i t l
  rw [Sensor.price,map_smul,norm_smul,show ‖(-2:ℝ)‖ = 2 by norm_num]
  have g := pow_le_pow_left₀ (by positivity) (u X Y e n s i t l) 2
  have z := mul_le_mul_of_nonneg_left g k.le
  unfold K at z ⊢
  unfold D
  linear_combination z/2

/-- One fixed launch, geometry, cutoff and rim. The bound is independent
of both exposure parameters, including either or both infinite, and applies
simultaneously to every measurable detector containing the rim. -/
theorem extended_prices (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L) (q : 0 < δ) :
    let D := Sensor.rim v w Λ δ
    ∃ m > (0:ℝ), ∀ {α : Fin 6 → ℝ} {K : ℝ} (r : Physical d L hi α K),
      ∀ X Y : ℝ≥0∞, ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
      let U := (-2:ℝ) • extendedJet r s t X Y
      m*(1+s+t)^2 ≤ totalPrice U ∧
      ∀ B : Set Space, D ⊆ B → ∀ e : Space, ‖e‖ = 1 →
        m*(1+(s+t)*‖rateRead d D e‖)^2 ≤ Sensor.price B e U := by
  intro D
  obtain ⟨m,i,k⟩ := extended_weighted r₀ p q
  obtain ⟨a,l,g⟩ := extended_weighted r₀ p zero_lt_one
  obtain ⟨e,n,o⟩ := some_polarization d
  let E := Sensor.rim v w Λ 1
  let z := ‖rateRead d E e‖
  have h : 0 < z := norm_pos_iff.mpr o
  refine ⟨min (a*(min 1 z)^2) m,by positivity,?_⟩
  intro α K r X Y s u t w U
  constructor
  · have b := Relaxation.probe_cap E n
    have c : ‖Sensor.probe E e U‖ ≤ ‖U‖ :=
      ((Sensor.probe E e).le_of_opNorm_le b _).trans_eq (one_mul _)
    have f : Sensor.price E e U ≤ totalPrice U := by
      have p : 0 < pressureUnit * SI.light^3 := by norm_num [pressureUnit,Fusion.keV,SI.light]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) c 2) p.le) (by norm_num)
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _))
      (le_trans ?_ ((g X Y e n s u t w).trans f))
    rw [mul_assoc,← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) l.le
    calc
      _ = min 1 z + (s+t)*min 1 z := by ring
      _ ≤ _ := add_le_add (min_le_left _ _)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (add_nonneg u w))
  intro B j e n
  exact (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)).trans
    ((k X Y e n s u t w).trans (Sensor.price_mono j e _))

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
