/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetGlobal

/-! # A relative quartic clock for the physical fields -/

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


theorem signature_close (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L) (m : 0 < η) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K : ℝ} (r : Physical d L hi α K), ∀ t ∈ Ioc (0:ℝ) (c/Angular.six α),
      t ∈ Icc (0:ℝ) 10 ∧
      ‖signature r t - coefficient r (α 0) (α 2)‖ ≤ η*(1+α 0+α 2) := by
  let k := ‖Onset.project‖ + 1
  have j : 0 < k := by unfold k; positivity
  obtain ⟨c,q,u⟩ := field_six r₀ p (div_pos m j)
  refine ⟨c,q,?_⟩
  intro α h K r t i
  have l : Angular.six α * t ≤ c := by
    rw [mul_comm]
    exact (le_div_iff₀ (zero_lt_one.trans_le (six_one h))).mp i.2
  refine ⟨⟨i.1.le,(le_mul_of_one_le_left i.1.le (six_one h)).trans
    (l.trans (q.2.trans (by norm_num)))⟩,?_⟩
  have g := Onset.project.le_of_opNorm_le (le_add_of_nonneg_right zero_le_one)
    (normalizedChange r t - coefficient r₀ (α 0) (α 2))
  rw [map_sub,active] at g
  rw [signature,coefficient,baseline_unique r₀ r]
  apply g.trans
  exact (mul_le_mul_of_nonneg_left (u α h r t i.1 l) j.le).trans_eq
    (by rw [← mul_assoc,mul_div_cancel₀ _ j.ne'])

/-- A single exposure threshold works for any measured coefficient
priced above a prescribed fraction of the squared active-rate scale. -/
theorem relative_clock (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L)
    {m : ℝ} (j : 0 < m) (y : η ∈ Ioo (0:ℝ) 1) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K : ℝ} (r : Physical d L hi α K),
      let U := coefficient r (α 0) (α 2)
      let R := 1+α 0+α 2
      let T := c/Angular.six α
      (m*R^2 ≤ totalPrice U → Tritium.Fits (totalJoules r) (totalPrice U) η T) ∧
      ∀ D : Set Space, MeasurableSet D → ∀ e : Space, ‖e‖ = 1 →
      m*R^2 ≤ Sensor.price D e U →
      Tritium.Fits (polarized r D e) (Sensor.price D e U) η T := by
  obtain ⟨δ,q,w⟩ := relative_transfer j y.1 y.2
  obtain ⟨c,i,G⟩ := signature_close r₀ p q
  refine ⟨c,i,?_⟩
  intro α h K r U R T
  have b : 0 < R := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg zero_lt_one (h 0)) (h 2)
  constructor
  · intro l t ht
    obtain ⟨k,a⟩ := G α h r t ht
    refine w R b ‖signature r t‖ ‖U‖ _ _ t (norm_nonneg _) (norm_nonneg _) ht.1 ?_ rfl l
      ((abs_norm_sub_norm_le ..).trans a)
    rw [(normalized_energy _ 0 r MeasurableSet.univ k).2,totalPrice]
    ring
  intro D z e n l t ht
  obtain ⟨k,a⟩ := G α h r t ht
  apply w R b ‖Sensor.probe D e (signature r t)‖ ‖Sensor.probe D e U‖ _ _ t
    (norm_nonneg _) (norm_nonneg _) ht.1 _ rfl l
  · exact (Onset.probe_gap D e n (Onset.project_idempotent _) (active r _ _)).trans a
  rw [(normalized_energy D e r z k).1,Sensor.price]
  ring

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
