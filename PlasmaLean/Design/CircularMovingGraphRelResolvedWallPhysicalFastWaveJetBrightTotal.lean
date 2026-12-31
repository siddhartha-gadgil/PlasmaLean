/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetBrightClock

/-! # Sharp total-energy timing uniform over all other rates -/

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


theorem bright_signature (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L) (m : 0 < η) :
    ∃ R > (0:ℝ), ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    R ≤ α 0+α 2 →
    ∀ {K : ℝ} (r : Physical d L hi α K), ∀ t ∈ Ioc (0:ℝ) (c/(1+α 0+α 2)),
      t ∈ Icc (0:ℝ) 10 ∧
      ‖signature r t - coefficient r (α 0) (α 2)‖ ≤ η*(1+α 0+α 2) := by
  have e : 0 < η / 4 := by positivity
  obtain ⟨c,q,u⟩ := pair_approximation r₀ p e
  obtain ⟨B,f,k⟩ := transition_bounded r₀ p
  let R := (B + ‖jet r₀ 0 0‖)/(η/4)
  refine ⟨R,div_pos (add_pos_of_pos_of_nonneg f (norm_nonneg _)) e,c,q,?_⟩
  intro α h w K r t i
  have z : 1 ≤ 1+α 0+α 2 := (le_add_of_nonneg_right (h 0)).trans (le_add_of_nonneg_right (h 2))
  have l : (1+α 0+α 2) * t ≤ c := by
    rw [mul_comm]
    exact (le_div_iff₀ (zero_lt_one.trans_le z)).mp i.2
  refine ⟨⟨i.1.le,(le_mul_of_one_le_left i.1.le z).trans
    (l.trans (q.2.trans (by norm_num)))⟩,?_⟩
  let P := prediction r (α 0) (α 2) (α 1*t) (α 4*t)
  have k₀ : ‖P - jet r (α 0) (α 2)‖ ≤ η/4*(1+α 0+α 2) := by
    unfold P
    rw [prediction,transition_fixed r₀ r,intrinsic r₀ r,tangent_jet r₀]
    rw [show ∀ x y z : MaxwellGroup.State, x-y+z-x = z-y by intros; abel]
    refine (norm_sub_le ..).trans ((add_le_add (k _ _) le_rfl).trans ?_)
    rw [mul_comm,← div_le_iff₀ e,add_assoc]
    exact w.trans (le_add_of_nonneg_left zero_le_one)
  have j := (norm_sub_le_norm_sub_add_norm_sub _ P _).trans
    (add_le_add (u α h r t i.1 l) k₀)
  rw [signature,← active r (α 0) (α 2),← map_sub]
  refine (Relaxation.contraction electric_projection _).trans ?_
  have a := mul_le_mul_of_nonneg_left j (by norm_num : (0:ℝ) ≤ 2)
  nth_rw 1 [show (2:ℝ) = ‖(-2:ℝ)‖ by norm_num] at a
  rw [← norm_smul,smul_sub,jet,smul_inv_smul₀ (by norm_num : (-2:ℝ) ≠ 0)] at a
  exact a.trans_eq (by ring)

theorem high_total (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L)
    (j : η ∈ Ioo (0:ℝ) 1) :
    ∃ R > (0:ℝ), ∃ c ∈ Ioc (0:ℝ) 1, ∃ C > (0:ℝ),
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → R ≤ α 0+α 2 →
    ∀ {K : ℝ} (r : Physical d L hi α K),
      Tritium.Fits (totalJoules r) (totalPrice (coefficient r (α 0) (α 2))) η
        (c/(1+α 0+α 2)) ∧
      ∀ U T : ℝ, T ≤ 10 → Tritium.Fits (totalJoules r) U η T → T ≤ C/(1+α 0+α 2) := by
  obtain ⟨m,im,u⟩ := total_floor r₀ p
  obtain ⟨ε,pε,z⟩ := relative_transfer im j.1 j.2
  obtain ⟨R,i,c,h,w⟩ := bright_signature r₀ p pε
  obtain ⟨C,k,g⟩ := upper_clock r₀ p zero_lt_one j
  refine ⟨R,i,c,h,C,k,?_⟩
  intro α l b K r
  refine ⟨?_,fun U T q => (g α l r U T q).1⟩
  intro t ht
  obtain ⟨k,p₁⟩ := w α l b r t ht
  have j : 0 < 1+α 0+α 2 := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg zero_lt_one (l 0)) (l 2)
  refine z _ j ‖signature r t‖ ‖coefficient r (α 0) (α 2)‖ _ _ t (norm_nonneg _)
    (norm_nonneg _) ht.1 ?_ rfl (u r _ (l 0) _ (l 2))
    ((abs_norm_sub_norm_le ..).trans p₁)
  rw [(normalized_energy _ 0 r MeasurableSet.univ k).2,totalPrice]
  ring

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
