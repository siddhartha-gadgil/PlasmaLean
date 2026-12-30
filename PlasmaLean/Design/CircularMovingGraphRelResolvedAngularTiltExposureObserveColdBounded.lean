/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveColdTiming
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceMeasure

/-! # Cold detectors with a bounded dipole pair, without polarization assumptions -/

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


namespace Sensor

/-- For bounded deuterium and electron rates, no polarization assumption
is needed. A single constant works for all rates of all other species,
and only tritium enters the time denominator. -/
theorem bounded_cold {R γ η : ℝ} (r₀ : Measurement dc) (p₀ : ∀ i, 0 ≤ α i)
    (o : Exposure.Off dc δ) (q : 0 < γ) (u : 0 ≤ R) (j : η ∈ Ioo (0:ℝ) 1) :
    ∃ a ∈ Ioc (0:ℝ) 1, ∃ B > (0:ℝ),
    ∀ ξ : Fin 6 → ℝ, (∀ i, 0 ≤ ξ i) → ξ 0 ≤ R → ξ 2 ≤ R →
    ∀ y : BalancedPulse b W S w Λ L F hi (fun i z => ξ i/z^3), ∀ r : Measurement y,
    ∀ D : Set Space, MeasurableSet D → rim v w Λ γ ⊆ D → D ⊆ rim v w Λ δ →
    ∀ e : Space, ‖e‖ = 1 →
      TimeBand (measuredJoules y D e r) (price D e (affine dc (ξ 0) (ξ 2))) η 1
        (a/max 1 (ξ 1)) B := by
  obtain ⟨m,i,f⟩ := bounded_rates r₀ p₀ q u
  obtain ⟨ρ,h,w₀⟩ := relative_transfer i j.1 j.2
  obtain ⟨a,g,z⟩ := o.electric_lower R h
  refine ⟨a,g,lateBound (linearPrice b w Λ L) m η,?_,?_⟩
  · unfold lateBound
    positivity
  intro ξ p l k y r D h₁ h₂ h₃ e n
  let A := affine dc (ξ 0) (ξ 2)
  have hy : project A = A := slope_electric y ((slope_iff dc r p).mpr rfl)
  have dW := h₃.trans (rim_inside dc δ)
  have pos := zero_lt_one.trans_le (le_max_left (1:ℝ) (ξ 1))
  have c : m*(1:ℝ)^2 ≤ price D e A := by
    rw [one_pow,mul_one]
    exact (f e n _ ⟨p 0,l⟩ _ ⟨p 2,k⟩).trans (price_mono h₂ e A)
  refine timeBand_of_bounds j.2 i le_rfl ⟨div_pos g.1 pos,(div_le_one pos).mpr
    (g.2.trans (le_max_left ..))⟩ c ?_ ?_
  · intro t ht
    rw [measured_eq y D e r h₁ dW ht]
    exact (joules_le y D e n t).trans (electric_linear r ht)
  intro t ht x
  have m₀ : t ∈ Icc (0:ℝ) 10 := ⟨ht.1.le,ht.2.trans (by norm_num)⟩
  rw [measured_eq y D e r h₁ dW m₀]
  refine w₀ 1 zero_lt_one _ ‖probe D e A‖ _ _ t (norm_nonneg _) (norm_nonneg _) ht.1
    (directional_exact y D e t) rfl c ?_
  rw [mul_one]
  apply (abs_norm_sub_norm_le ..).trans
  rw [← map_sub]
  apply (Exposure.local_probe (A:=normalizedElectric y t - A) h₃ e n
    (by rw [map_sub,normalizedElectric,project_idempotent,hy])).trans
  apply z ξ p l k y r t ht.1
  rw [one_mul] at x
  exact (mul_comm _ _).trans_le ((le_div_iff₀ pos).mp x)

end Sensor

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
