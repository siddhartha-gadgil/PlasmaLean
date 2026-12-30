/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatSource

/-! # Preassigned capacity for either mode of heat collection -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Mild Rel.Transfer Mollifier Column
open Mild.Pulse Flight Rel.Kernel.Local.Reaction PhaseData
open scoped Classical
open Spatial Cuts PhotonCost Withdrawal
namespace Removal
open Distributed MeteredRun
open scoped Interval

variable {τ β c e M w Λ L F t A B C : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S₀ : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b₀ : Family J x e M 10} {U : ℝ → Space → Cell}

variable {ρ ε K Δ : ℝ} {α : Fin 6 → ℝ} {D : Set Space}
    {b : Family J x (chargeUnit ε) M 10}
    {d : BalancedPulse b W S₀ w Λ L F hi rate} {r : Measurement d}

theorem capacity_bound (h : Envelope v Λ D r.cells) (pd : 0 < Δ) :
    Integrable (capacity D (provision b.P Δ)) ∧
    (∫ z, capacity D (provision b.P Δ) z) ≤
      (SI.light*Λ)^3 * volume.real v.W * provision b.P Δ := by
  have k := h.compact
  have l := mul_pos light_pos d.length
  refine ⟨(integrable_indicator_iff k.measurableSet).mpr
    (integrableOn_const k.measure_lt_top.ne),?_⟩
  rw [Distributed.capacity,integral_indicator k.measurableSet,setIntegral_const,smul_eq_mul,
    ← Dilation.volume_scale l v.wall.wall.op.measurableSet]
  exact mul_le_mul_of_nonneg_right
    (measureReal_mono h.isolated.inside (vessel_finite v l)) (provision_pos b.P pd).le

/-- A separate ideal reservoir at every point, with either just the
controller or both channels captured locally. -/
theorem stores (h : Envelope v Λ D r.cells) (pd : 0 < Δ) :
    ∀ q, q = controller v.a.p b.P r.cells ∨ q = Distributed.cooling v.a.p b.P r.cells →
      Distributed.Source D (Distributed.ceiling b.P) q ∧
      Passive D q (provision b.P Δ) Δ (temperature D q (provision b.P Δ)) := by
  intro q i
  have j : Distributed.Source D (Distributed.ceiling b.P) q := by
    rcases i with rfl|rfl
    · exact (channels h).2
    exact source h
  exact ⟨j,install j pd⟩

/-- Local capture of the controller and accounting for photons at
emission recover the full dose, in joules. -/
theorem inventory (h : Envelope v Λ D r.cells) (pd : 0 < Δ) (ht : t ∈ Icc (0:ℝ) 10) :
    (∫ z, absorbed D b.P Δ (Distributed.cooling v.a.p b.P r.cells) t z) =
    (∫ z, Distributed.gain D (Operation.powers v.a.p b.P r.cells).rad t z) +
    (∫ z, absorbed D b.P Δ (controller v.a.p b.P r.cells) t z) := by
  obtain ⟨m,n⟩ := channels h
  rw [absorbed_eq (source h) pd,absorbed_eq n pd,
    ← integral_add (m.spatial_balance ht).1 (n.spatial_balance ht).1]
  apply integral_congr_ae
  filter_upwards with z
  rw [cooling_split]
  exact m.gain_add n t z

end Removal

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
