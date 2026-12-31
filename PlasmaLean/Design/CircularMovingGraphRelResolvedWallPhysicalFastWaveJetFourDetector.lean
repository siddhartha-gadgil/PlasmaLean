/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFourCompare

/-! # Relative precision of polarized readings with only four short exposures -/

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

theorem signature_four (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L) (m : 0 < η) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K : ℝ} (r : Physical d L hi α K), ∀ t ∈ Ioc (0:ℝ) (c/four α),
      t ∈ Icc (0:ℝ) 10 ∧
      ‖signature r t - coefficient r (α 0) (α 2)‖ ≤ η*(1+α 0+α 2) := by
  obtain ⟨c,q,u⟩ := approximation_four r₀ p (half_pos m)
  refine ⟨c,q,?_⟩
  intro α h K r t i
  have l : four α * t ≤ c := by
    rw [mul_comm]
    exact (le_div_iff₀ (zero_lt_one.trans_le (four_one h))).mp i.2
  refine ⟨⟨i.1.le,(le_mul_of_one_le_left i.1.le (four_one h)).trans
    (l.trans (q.2.trans (by norm_num)))⟩,?_⟩
  rw [signature,← active r (α 0) (α 2),← map_sub]
  refine (Relaxation.contraction electric_projection _).trans ?_
  have a := mul_le_mul_of_nonneg_left (u α h r t i.1 l)
    (by norm_num : (0:ℝ) ≤ 2)
  nth_rw 1 [show (2:ℝ) = ‖(-2:ℝ)‖ by norm_num] at a
  rw [← norm_smul,jetError,smul_sub,jet,smul_inv_smul₀ (by norm_num : (-2:ℝ) ≠ 0)] at a
  exact a.trans_eq (by ring)

theorem detector_four (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L)
    (q : 0 < δ) (j : η ∈ Ioo (0:ℝ) 1) :
    ∃ ε > (0:ℝ), ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K : ℝ} (r : Physical d L hi α K),
    ∀ D : Set Space, MeasurableSet D → Sensor.rim v w Λ δ ⊆ D →
    ∀ e : Space, ‖e‖ = 1 → ∀ σ > (0:ℝ), Precise d D ε σ →
      Tritium.Fits (polarized r D e) (Sensor.price D e (coefficient r₀ (α 0) (α 2)))
        η (min c σ / four α) := by
  obtain ⟨m,u,k⟩ := common_floor r₀ p q
  obtain ⟨l,o,w⟩ := relative_floor u (norm_nonneg (baseline r₀))
  obtain ⟨ε,jε,y⟩ := relative_transfer o j.1 j.2
  obtain ⟨c,i,G⟩ := shifted_four r₀ p (half_pos jε)
  refine ⟨ε/2,half_pos jε,c,i,?_⟩
  intro α v K r D g h e n σ _ z t ht
  have f : four α*t ≤ min c σ := by
    rw [mul_comm]
    exact (le_div_iff₀ (zero_lt_one.trans_le (four_one v))).mp ht.2
  have b := f.trans (min_le_left ..)
  have a : t ∈ Icc (0:ℝ) 10 := ⟨ht.1.le,(le_mul_of_one_le_left ht.1.le
    (four_one v)).trans (b.trans (i.2.trans (by norm_num)))⟩
  let U := coefficient r₀ (α 0) (α 2)
  have J := comparison_four D e r₀ r (half_pos jε).le ht.1 v (G α v r t ht.1 b)
    n z (f.trans (min_le_right ..))
  rw [two_mul,add_halves] at J
  exact y (1+‖baseline r₀‖+‖Sensor.probe D e U‖) (by positivity)
    ‖Sensor.probe D e (signature r t)‖ ‖Sensor.probe D e U‖ _ _ _ (norm_nonneg _) (norm_nonneg _) ht.1
    (by rw [(normalized_energy D e r g a).1,Sensor.price]; ring) rfl
    (w U D e (k _ D h e n _ (v 0) _ (v 2))) J

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
