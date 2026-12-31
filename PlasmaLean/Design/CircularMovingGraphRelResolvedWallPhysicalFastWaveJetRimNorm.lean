/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimError

/-! # Weighted lower bounds for the measured field amplitudes -/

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


theorem price_scale {m : ℝ} (p : 0 < m) :
    ∃ z > (0:ℝ), ∀ x y : ℝ, 0 ≤ y →
      m*x^2 ≤ pressureUnit * SI.light^3 * y^2 / 8 → z*x ≤ y := by
  let k := pressureUnit * SI.light^3 / 8
  have g : 0 < k := by norm_num [k,pressureUnit,Fusion.keV,SI.light]
  refine ⟨Real.sqrt (m/k),by positivity,?_⟩
  intro x y h j
  apply le_of_sq_le_sq _ h
  rw [mul_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div]
  exact (div_le_iff₀ g).mpr (j.trans_eq (by unfold k; ring))

theorem wavePair_norm (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L) (q : 0 < δ) :
    let D := Sensor.rim v w Λ δ
    ∃ m > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ {K : ℝ} (r : Physical d L hi α K), ∀ t : ℝ,
      m*(1+α 0+α 2) ≤ ‖wavePair r t‖ ∧
      ∀ B : Set Space, D ⊆ B → ∀ e : Space, ‖e‖ = 1 →
        m ≤ ‖Sensor.probe B e (wavePair r t)‖ := by
  intro D
  obtain ⟨m,h,w⟩ := wavePair_prices r₀ p q
  obtain ⟨z,i,k⟩ := price_scale h
  refine ⟨z,i,?_⟩
  intro α v K r t
  obtain ⟨l,j⟩ := w α v r t
  refine ⟨k _ _ (norm_nonneg _) l,?_⟩
  intro B f e n
  exact (le_mul_of_one_le_right i.le (le_add_of_nonneg_right
    (mul_nonneg (add_nonneg (v 0) (v 2)) (norm_nonneg _)))).trans
      (k _ _ (norm_nonneg _) (j B f e n))

theorem tolerance {m B : ℝ} (p : 0 < m) (b : 0 ≤ B) (j : 0 < η) :
    ∃ z > (0:ℝ), ∀ a ≥ m, 2*z*(1+2*B+a) ≤ η*a := by
  let k := 1+2*B+m
  have g : 0 < k := by unfold k; positivity
  refine ⟨η*m/(2*k),by positivity,?_⟩
  intro u h
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  have f := mul_le_mul_of_nonneg_left h
    (show 0 ≤ 2*η*(1+2*B) by positivity)
  unfold k
  linarith only [f]

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
