/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailIntensity

/-! # Convert the absolute discrepancy to relative error for any fitted coefficient -/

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

theorem five_relative {B η : ℝ} (b : 0 ≤ B) (e : 0 < η) :
    ∃ ρ ∈ Ioo (0:ℝ) 1, ∀ {t : ℝ} {F G : ℝ → ℝ},
      F t ≤ B → (∀ r : ℝ, ∃ s, Five t s ∧ η ≤ |F s-r|) →
      (∀ s, Five t s → |G s-F s| ≤ η/4) →
      ∀ r : ℝ, ∃ s, Five t s ∧ ρ*r < |G s-r| := by
  let R := B + η
  have c : 0 < R := by unfold R; positivity
  let ρ := min (1/2) (η/(4*R))
  have p : 0 < ρ := by unfold ρ; positivity
  have k : ρ ≤ 1/2 := min_le_left ..
  refine ⟨ρ,⟨p,k.trans_lt (by norm_num)⟩,?_⟩
  intro t F G h m n r
  by_contra! a
  have g := a t (.inl rfl)
  have v : 0 ≤ r := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans g) p
  have l : r ≤ 2*R := by
    unfold R
    linarith only [(abs_le.mp g).1,(abs_le.mp (n t (.inl rfl))).2,h,
      mul_le_mul_of_nonneg_right k v,e]
  have i : ρ*r ≤ η/2 := calc
    _ ≤ η/(4*R)*(2*R) := mul_le_mul (min_le_right ..) l v (by positivity)
    _ = η/2 := by field_simp; ring
  obtain ⟨s,u,o⟩ := m r
  have d := abs_sub_le (F s) (G s) r
  rw [abs_sub_comm (F s) (G s)] at d
  linarith only [o,d,n s u,(a s u).trans i,e]

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
