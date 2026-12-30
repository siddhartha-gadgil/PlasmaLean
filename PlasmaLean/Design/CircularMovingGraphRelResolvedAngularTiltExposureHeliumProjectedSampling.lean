/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumProjectedPair

/-! # Simultaneous projected sampling across arbitrary varying windows -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure

namespace Helium

/-- A finite mesh and a common tolerance exclude every fitted quartic
simultaneously for every unit direction and every detector containing U.
The probes and their domains can vary with the angular rates. -/
theorem projected_sampling (d₀ : BalancedPulse b W S w Λ L F hi rate) (R : ℝ)
    (U : Set Space) (k : ∀ e : Space, ‖e‖ = 1 → ¬ Tendsto (fun n : ℕ =>
      Real.exp (-freq 1950 * n) • Sensor.probe U e (packetWave d₀ (-(n:ℝ)))) atTop (𝓝 0)) :
    ∃ N : ℕ, ∃ η ∈ Ioo (0:ℝ) 1, ∃ c ∈ Ioc (0:ℝ) 1, ∃ Y ≥ (2:ℝ),
      ∀ ξ : Fin 6 → ℝ, (∀ i, 0 ≤ ξ i) → ξ 0 ≤ R → ξ 2 ≤ R → ξ 1 ≤ c*ξ 4 → Y ≤ ξ 4 →
      ∀ d : BalancedPulse b W S w Λ L F hi (Mixed.clock ξ), ∀ r : Measurement d,
      ∀ D : Set Space, MeasurableSet D → U ⊆ D → D ⊆ expand Λ v.W →
      ∀ E : Space, ‖E‖ = 1 → MissSample (Sensor.measuredJoules d D E r) N (ξ 4) η := by
  by_contra! fail
  let η (n : ℕ) := 1/((n:ℝ)+2)
  have e (n : ℕ) : η n ∈ Ioo (0:ℝ) 1 := by
    unfold η
    exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])⟩
  choose ξ p l r h t d u D dm inc sub E normE bad using fun n : ℕ =>
    fail n _ (e n) _ ⟨(e n).1,(e n).2.le⟩ ((n:ℝ)+2) (le_add_of_nonneg_left (Nat.cast_nonneg _))

  have two (n : ℕ) : 2 ≤ ξ n 4 := (le_add_of_nonneg_left (Nat.cast_nonneg n)).trans (t n)
  have z (n : ℕ) : 0 < ξ n 4 := lt_of_lt_of_le (by positivity) (t n)
  have j : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have o : Tendsto η atTop (𝓝 0) := tendsto_const_nhds.div_atTop j
  have y : Tendsto (fun n => ξ n 4) atTop atTop := tendsto_atTop_mono t j
  have x : Tendsto (fun n => ξ n 1/ξ n 4) atTop (𝓝 0) :=
    squeeze_zero (fun n => div_nonneg (p n 1) (z n).le)
      (fun n => (div_le_iff₀ (z n)).mpr (h n)) o
  obtain ⟨a,f,Y,φ,q,g⟩ := extract d₀ R ξ p l r z y x
  let A (n m : ℕ) := normalizedElectric (d (φ n)) (sampleTime m/ξ (φ n) 4)
  let G (s : ℝ) := prompt a d₀ s + Y
  have lim (m : ℕ) : Tendsto (fun n => A n m) atTop (𝓝 (G (sampleTime m))) := by
    apply Metric.tendsto_nhds.mpr
    intro ρ c
    filter_upwards [g _ (sampleTime_pos m) _ (half_pos c)] with n z₁
    rw [dist_eq_norm]
    exact (z₁ (d _) (u _)).trans_lt (half_lt_self c)
  have cmp (m i : ℕ) : ∀ᶠ n in atTop,
      (1-η (φ n))*‖Sensor.probe (D (φ n)) (E (φ n)) (A n m)‖^2 ≤
      (1+η (φ n))*‖Sensor.probe (D (φ n)) (E (φ n)) (A n i)‖^2 := by
    filter_upwards [q.tendsto_atTop.eventually (eventually_ge_atTop m),
      q.tendsto_atTop.eventually (eventually_ge_atTop i)] with n a b
    exact Sampling.pair _ (u _) _ _ (dm _) (sub _) (two _) (e _) (bad (φ n)) a b
  obtain ⟨Q,b,c⟩ := Sampling.flat (A:=A) (G:=G) (o.comp q.tendsto_atTop) lim
    (e:=E ∘ φ) (D:=D ∘ φ) (fun n => normE (φ n)) (fun n => inc (φ n)) cmp
  exact Sampling.nonflat d₀ a f Y Q b k c

end Helium


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
