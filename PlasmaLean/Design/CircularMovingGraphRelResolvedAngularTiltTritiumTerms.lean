/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumPair

/-! # Comparison of the complete scalar weak equation on a cold cap -/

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


namespace Tritium
open Relaxation Conduction.Transit.Heat Sample Transport Rel.Average
open Rel.Transfer Rel.Kernel.Local.Reaction
variable {a h g : Space → ℝ} {i : Fin 6}

variable {β' : Fin 6 → ℝ} {dd : BalancedPulse b W S w Λ L F hi (fun i z => β' i/z^3)}
  {r : Measurement dc} {r' : Measurement dd} {U : Set Space} {H : Species.Phase → ℝ}

variable {G G' : Space → Space → ℝ} {C R : ℝ}

theorem Good.moment (s : Good r K t) (s' : Good r' K t) (q : α i = β' i)
    (ca : Continuous a) (ka : HasCompactSupport a) (ch : Continuous h) (kh : HasCompactSupport h)
    (p : 0 ≤ C) (p₁ : 0 ≤ R) (b₁ : ∀ z, ‖a z‖ ≤ C) (b₂ : ∀ z, ‖z‖ ≤ L → ‖h z‖ ≤ R) :
    ‖Relaxation.moment i a h r.cells t - Relaxation.moment i a h r'.cells t‖ ≤
      C*R*budgetPrice (tsupport a) (K+K) L 0*t := by
  rw [tensor_eq ka r,tensor_eq ka r']
  exact (tensor_probe ca ch kh C R p p₁ b₁ b₂).compare ka (by simp) s s' q

theorem Image.terms (e : Image h g) (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (r₀ : Measurement d₀) (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) (c : Cold d₀ a)
    (ch : ContDiff ℝ 2 h) (kh : HasCompactSupport h)
    (cg : Continuous g) (kg : HasCompactSupport g) (K : ℝ) (i : Fin 6) (R : ℝ) (pR : 0 ≤ R) :
    ∃ B ≥ (0:ℝ), ∀ {α β' : Fin 6 → ℝ}
      {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}
      {dd : BalancedPulse b W S w Λ L F hi (fun i z => β' i/z^3)}
      {r : Measurement dc} {r' : Measurement dd} {t : ℝ},
      Good r K t → Good r' K t → α i = β' i →
      α 2 = 0 → β' 2 = 0 → |α i| ≤ R →
      ‖change r i a h t - change r' i a h t‖ ≤ B*t := by
  obtain ⟨C,j,p⟩ := cold_source d₀ r₀ ca ka c ch kh K
  obtain ⟨D,k,m⟩ := moving_compare d₀ r₀ ca ka ch kh K i
  obtain ⟨Z,u⟩ := kg.exists_bound_of_continuous cg
  obtain ⟨X,v,x⟩ := probes ca ka
  have z : 0 ≤ Z := (norm_nonneg _).trans (u 0)
  have n := budget_nonneg (tsupport a) (K+K) L 0
  refine ⟨C+C+(D+R*(X*Z*budgetPrice (tsupport a) (K+K) L 0)),by positivity,?_⟩
  intro α β' d d' r r' t s s' eq a₀ b₀ a₁
  have l := s.moment s' eq ca.continuous ka cg kg v z x.value (fun y _ => u y)
  rw [e.equation r s.time,e.equation r' s'.time,add_sub_add_comm,
    add_sub_add_comm (∫ z, motion _ _ _ _ _ z),← eq,← mul_sub,
    add_mul,add_mul,add_mul,mul_assoc R]
  refine (norm_add_le ..).trans (add_le_add
    ((norm_sub_le ..).trans (add_le_add (p s a₀ i) (p s' b₀ i)))
    ((norm_add_le ..).trans (add_le_add (m s s' eq) ?_)))
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul a₁ l (norm_nonneg _) pR

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
