/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionJoules

/-! # Measured decrease and limiting law for magnetic self-energy -/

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


open Spectral.Full (realTime)

theorem self_limit {ι : Type*} {f : Filter ι} {A : ι → Fin 6 → ℝ} {R T : ι → ℝ}
    {U : Fin 6 → ℝ≥0∞} (r₀ : Physical d L hi a K₀) (m : b.Q ≤ L)
    (r : ∀ i, Physical d L hi (A i) (R i)) (h : ∀ i j, 0 ≤ A i j)
    (small : Tendsto T f (𝓝[>] 0))
    (j : ∀ k : Fin 6, k = 0 ∨ k = 2 →
      Tendsto (fun i => ENNReal.ofReal (A i k*T i)) f (𝓝 (U k))) :
    Tendsto (fun i => (selfJoules (r i) 0 - selfJoules (r i) (T i))/T i^2) f
      (𝓝 (magneticLoss d U)) := by
  let z i k := if k = 0 ∨ k = 2 then realTime (A i) (T i) k else U k
  have l : Tendsto z f (𝓝 U) := by
    rw [tendsto_pi_nhds]
    intro k
    by_cases e : k = 0 ∨ k = 2
    · simp only [z,ite_eq_left e]
      exact j _ e
    simp only [z,ite_eq_right e]
    exact tendsto_const_nhds
  have g : Tendsto (fun i => magneticLoss d (z i)) f (𝓝 (magneticLoss d U)) :=
    tendsto_const_nhds.mul ((Moment.crossLoss_cont d).continuousAt.tendsto.comp l)
  have e : Tendsto (fun i => (selfJoules (r i) 0 - selfJoules (r i) (T i))/T i^2 -
      magneticLoss d (z i)) f (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η y
    obtain ⟨c,u,k⟩ := self_law r₀ m (half_pos y)
    filter_upwards [small.eventually (Ioc_mem_nhdsGT u.1)] with i p
    have e : magneticLoss d (z i) = magneticLoss d (realTime (A i) (T i)) := by
      rw [magneticLoss,Moment.crossLoss,Moment.induction_only _ (z i)
        (realTime (A i) (T i)) (by simp [z]) (by simp [z]) ]
      rfl
    have q := pow_pos p.1 2
    rw [Real.dist_eq,sub_zero,e,div_sub' q.ne',abs_div,abs_of_pos q,mul_comm (T i^2)]
    exact ((div_le_iff₀ q).mpr (k _ (h i) (r i) _ p)).trans_lt (half_lt_self y)
  simpa only [sub_add_cancel,zero_add] using e.add g

/-- Uniform in the other four rates on any exposure range bounded
away from simultaneous zero of the two dipoles. -/
theorem self_drop (r₀ : Physical d L hi a K₀) (m : b.Q ≤ L) (p : 0 < σ) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ {K : ℝ} (r : Physical d L hi α K), ∀ t ∈ Ioc (0:ℝ) c,
      σ ≤ (α 0+α 2)*t → selfJoules r t < selfJoules r 0 := by
  let P := pressureUnit * SI.light^3
  have p₀ : 0 < P := by norm_num [P,pressureUnit,Fusion.keV,SI.light]
  have u := Moment.anchor_pos d
  let H := P * (Moment.anchor d / 6 * min 1 σ)
  have q : 0 < H := by unfold H; positivity
  obtain ⟨c,i,k⟩ := self_law r₀ m (half_pos q)
  refine ⟨c,i,?_⟩
  intro α h K r t w e
  have y : H ≤ magneticLoss d (realTime α t) :=
    mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (min_le_min le_rfl e) (by positivity : 0 ≤ Moment.anchor d / 6)).trans
        (Moment.crossLoss_floor d h w.1.le)) p₀.le
  have z := mul_lt_mul_of_pos_right ((half_lt_self q).trans_le y) (pow_pos w.1 2)
  linarith only [z,(abs_le.mp (k α h r t w)).1]

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
