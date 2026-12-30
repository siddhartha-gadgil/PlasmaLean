/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesSignalUniform

/-! # A uniform fitted-duration upper estimate from the tritium grid -/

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

/-- A uniform upper bound for arbitrary fitted coefficients, not depending
on the tolerance once it is sufficiently small. -/
theorem uniform_duration (d₀ : BalancedPulse b W S w Λ L F hi rate)
    {γ : ℝ} (q : 0 < γ) (R : ℝ) :
    ∃ C > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), η ∈ Ioo (0:ℝ) 1 ∧
    ∀ ξ : Fin 6 → ℝ, (∀ i, 0 ≤ ξ i) → ξ 0 ≤ R → ξ 2 ≤ R →
    ∀ y : BalancedPulse b W S w Λ L F hi (fun i z => ξ i/z^3), ∀ r : Measurement y,
    ∀ H T : ℝ, T ≤ 10 →
    (Tritium.Fits (electricJoules y) H η T → T ≤ C/max 1 (ξ 1)) ∧
    ∀ D : Set Space, MeasurableSet D → Sensor.rim v w Λ γ ⊆ D → D ⊆ expand Λ v.W →
    ∀ e : Space, ‖e‖ = 1 →
      Tritium.Fits (Sensor.measuredJoules y D e r) H η T → T ≤ C/max 1 (ξ 1) := by
  obtain ⟨N,ρ,k,Y,j,g⟩ := uniform_test d₀ q R 1
  let C := max (10*Y) (5*(N:ℝ))
  have p := zero_lt_one.trans_le j
  refine ⟨C,lt_of_lt_of_le (by positivity) (le_max_left ..),?_⟩
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds k.1)] with η u h
  have i : 0 < η := u
  have l : η < ρ := h
  refine ⟨⟨i,l.trans k.2⟩,?_⟩

  intro ξ hp hz he y r H T t
  rcases le_total Y (ξ 1) with b | b
  · obtain ⟨m,hm,w⟩ := g ξ hp hz he b
    have m₁ : 1 ≤ (m:ℝ) := by exact_mod_cast (le_max_left ..).trans hm.1
    have m₂ : (m:ℝ) ≤ N := by exact_mod_cast hm.2
    have x := (((w.smaller i l.le).2 y r).duration (T:=T) (H:=H) m₁ (p.trans_le b))
    have c : 5*(m:ℝ)/ξ 1 ≤ C/max 1 (ξ 1) := by
      rw [max_eq_right (j.trans b)]
      exact div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left m₂ (by norm_num : (0:ℝ) ≤ 5)).trans (le_max_right ..))
        (p.le.trans b)
    exact ⟨fun f => (x.1 f).le.trans c, fun _ o a z _ n f => (x.2 _ o a z _ n f).le.trans c⟩
  have z := max_le j b
  have c : T ≤ C/max 1 (ξ 1) := by
    apply t.trans
    exact (le_div_iff₀ (zero_lt_one.trans_le (le_max_left ..))).mpr
      ((mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ) ≤ 10)).trans (le_max_left ..))
  exact ⟨fun _ => c,fun _ _ _ _ _ _ _ => c⟩

end Rates


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
