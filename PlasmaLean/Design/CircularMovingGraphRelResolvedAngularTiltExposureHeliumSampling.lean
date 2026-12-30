/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumSamplingLimit
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixed

/-! # Uniform rejection of quartic refits at finitely many fixed helium exposures -/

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
open LaunchStress
open Bath (Direction)
open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open Rel.Collision (Incident)
variable {i : Incident} {p q j : Space} {o : Direction} {a : ℝ}
variable {f : ℝ → ℝ}

/-- A common grid suffices as soon as every tritium-negligible sequence has a
subsequential electric limit with nonconstant squared norm on the sample times.
The permitted tritium fraction, threshold and tolerance are fixed together. -/
theorem sampling (_d₀ : BalancedPulse b W S w Λ L F hi rate) (R : ℝ)
    (recover : ∀ α : ℕ → Fin 6 → ℝ, (∀ n i, 0 ≤ α n i) → (∀ n, α n 0 ≤ R) →
      (∀ n, α n 2 ≤ R) → (∀ n, 0 < α n 4) → Tendsto (fun n => α n 4) atTop atTop →
      Tendsto (fun n => α n 1/α n 4) atTop (𝓝 0) →
      ∃ φ : ℕ → ℕ, ∃ G : ℝ → MaxwellGroup.State, StrictMono φ ∧
        (∀ s > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ n in atTop,
          ∀ d : BalancedPulse b W S w Λ L F hi (Mixed.clock (α (φ n))), Measurement d →
            ‖normalizedElectric d (s/α (φ n) 4) - G s‖ ≤ η) ∧
        ¬∃ D : ℝ, ∀ m, ‖G (sampleTime m)‖^2 = D) :
    ∃ N : ℕ, ∃ η ∈ Ioo (0:ℝ) 1, ∃ c ∈ Ioc (0:ℝ) 1, ∃ Y ≥ (2:ℝ),
      ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → α 0 ≤ R → α 2 ≤ R → α 1 ≤ c*α 4 → Y ≤ α 4 →
      ∀ d : BalancedPulse b W S w Λ L F hi (Mixed.clock α), Measurement d →
        MissSample (electricJoules d) N (α 4) η := by
  by_contra! fail
  let η (n : ℕ) := 1/((n:ℝ)+2)
  have e (n : ℕ) : η n ∈ Ioo (0:ℝ) 1 := by
    unfold η
    exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])⟩
  choose α p l r h t d u bad using fun n : ℕ =>
    fail n _ (e n) _ ⟨(e n).1,(e n).2.le⟩ ((n:ℝ)+2) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have z (n : ℕ) : 0 < α n 4 := lt_of_lt_of_le (by positivity) (t n)
  have j : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have o : Tendsto η atTop (𝓝 0) := tendsto_const_nhds.div_atTop j
  have y : Tendsto (fun n => α n 4) atTop atTop := tendsto_atTop_mono t j
  have x : Tendsto (fun n => α n 1/α n 4) atTop (𝓝 0) :=
    squeeze_zero (fun n => div_nonneg (p n 1) (z n).le)
      (fun n => (div_le_iff₀ (z n)).mpr (h n)) o
  obtain ⟨φ,G,q,k,v⟩ := recover α p l r z y x
  let A (n m : ℕ) := normalizedElectric (d (φ n)) (sampleTime m/α (φ n) 4)
  apply v
  apply common_limit (A:=A) (o.comp q.tendsto_atTop)
  · intro m
    apply Metric.tendsto_nhds.mpr
    intro δ e
    filter_upwards [k _ (sampleTime_pos m) _ (half_pos e)] with n g
    rw [dist_eq_norm]
    exact (g (d _) (u _)).trans_lt (half_lt_self e)
  intro m i
  filter_upwards [q.tendsto_atTop.eventually (eventually_ge_atTop m),
      q.tendsto_atTop.eventually (eventually_ge_atTop i)] with n a b
  exact fit_pair _ (z _) (e _) (bad (φ n)) a b

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
