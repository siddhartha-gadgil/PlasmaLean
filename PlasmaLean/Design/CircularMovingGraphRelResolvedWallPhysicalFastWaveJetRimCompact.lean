/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimDetect

/-! # A uniform lower bound through all finite tritium and helium exposures -/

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
theorem pair_fixed (A B : ℝ≥0∞) : (exposurePair A B).Fixed := by
  rintro i (rfl | rfl) <;> simp [exposurePair,exposures]

set_option maxHeartbeats 400000 in
theorem prediction_floor (r : Physical d L hi α K) (p : b.Q ≤ L) (q : 0 < δ) :
    let D := Sensor.rim v w Λ δ
    ∃ m > (0:ℝ), ∀ X Y : ℝ, ∀ e : Space, ‖e‖ = 1 → ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
      m*(1+(s+t)*‖rateRead d D e‖) ≤ ‖Sensor.probe D e (prediction r s t X Y)‖ := by
  intro D
  by_contra! j
  let y (n : ℕ) := ((n:ℝ)+1)⁻¹
  have hy : Tendsto y atTop (𝓝 0) := (tendsto_atTop_add_const_right _ _
    tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  choose X Y e u s i t k z using fun n => j (y n) (by unfold y; positivity)
  obtain ⟨⟨U,V⟩,φ,l,h⟩ := CompactSpace.tendsto_subseq
    (fun n => (ENNReal.ofReal (X n),ENNReal.ofReal (Y n)))
  have a : Tendsto (fun n => transition r (X (φ n)) (Y (φ n))) atTop
      (𝓝 (extended r U V)) := transition_limit r p h.fst_nhds h.snd_nhds
  obtain ⟨m,f,g⟩ := Spectral.Strip.floor r p q (pair_fixed U V)
  obtain ⟨n,j₁,j₂⟩ := ((a.eventually (Metric.ball_mem_nhds _ (half_pos f))).and
    ((hy.comp l.tendsto_atTop).eventually (gt_mem_nhds (half_pos f)))).exists
  let N := φ n
  let b₀ := 1+(s N+t N)*‖rateRead d D (e N)‖
  have b₁ : 1 ≤ b₀ := le_add_of_nonneg_right (mul_nonneg
    (add_nonneg (i N) (k N)) (norm_nonneg _))
  let P := Sensor.probe D (e N)
  have h₁ := P.le_of_opNorm_le (Relaxation.probe_cap D (u N))
    (transition r (X N) (Y N) - extended r U V)
  rw [one_mul,← dist_eq_norm] at h₁
  have b₂ : ‖P (prediction r (s N) (t N) (X N) (Y N)) -
      P (extendedJet r (s N) (t N) U V)‖ ≤ m/2 := by
    rw [← map_sub,prediction,extendedJet,add_sub_add_left_eq_sub]
    exact h₁.trans (le_of_lt j₁)
  have h₂ := (abs_le.mp ((abs_norm_sub_norm_le ..).trans b₂)).1
  have y₁ : m*b₀ ≤ ‖P (extendedJet r (s N) (t N) U V)‖ := g _ (u N) _ (i N) _ (k N)
  have y₂ : ‖P (prediction r (s N) (t N) (X N) (Y N))‖ < m/2*b₀ :=
    (z N).trans (mul_lt_mul_of_pos_right j₂ (zero_lt_one.trans_le b₁))
  linarith only [y₁,y₂,h₂,le_mul_of_one_le_right f.le b₁]

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
