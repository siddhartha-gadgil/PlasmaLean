/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesSignalSequence

/-! # A finite menu of sampling times from subsequential tests -/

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

namespace Rates

variable (a : Rates)

theorem finite_grids {ι : Type*} (P : ι → Prop) (y : ι → ℝ) (T : ι → ℕ → ℝ → Prop)
    (smaller : ∀ {x t η ρ}, T x t η → 0 < ρ → ρ ≤ η → T x t ρ)
    (recover : ∀ z : ℕ → ι, (∀ n, P (z n)) → Tendsto (fun n => y (z n)) atTop atTop →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᶠ t : ℕ in atTop,
        1 ≤ t ∧ ∃ η ∈ Ioo (0:ℝ) 1, ∀ᶠ n in atTop, T (z (φ n)) t η)
    (M : ℕ) :
    ∃ N : ℕ, ∃ η ∈ Ioo (0:ℝ) 1, ∃ Y ≥ (1:ℝ), ∀ x, P x → Y ≤ y x →
      ∃ t ∈ Icc (max 1 M) N, T x t η := by
  by_contra! fail
  have e (n : ℕ) : 1/((n:ℝ)+2) ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])⟩
  choose z p l bad using fun n : ℕ =>
    fail n _ (e n) ((n:ℝ)+1) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have k : Tendsto (fun n => y (z n)) atTop atTop :=
    tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one).trans (l n))
      tendsto_natCast_atTop_atTop
  obtain ⟨φ,i,h⟩ := recover z p k
  obtain ⟨t,⟨u,η,j,h'⟩,v⟩ := (h.and (eventually_ge_atTop M)).exists
  have a := i.tendsto_atTop
  have b : Tendsto (fun n => (φ n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp a
  obtain ⟨n,⟨w,r⟩,s⟩ := ((h'.and (a.eventually (eventually_ge_atTop t))).and
    (b.eventually (eventually_ge_atTop (1/η)))).exists
  have g : 1/((φ n:ℝ)+2) ≤ η :=
    (div_le_iff₀ (by positivity)).mpr (by
      rw [mul_comm]
      exact (div_le_iff₀ j.1).mp (s.trans (le_add_of_nonneg_right (by norm_num))))
  exact bad (φ n) t ⟨max_le u v,r⟩ (smaller w (e _).1 g)

end Rates

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
