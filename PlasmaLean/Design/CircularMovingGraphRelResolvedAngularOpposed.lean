/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularActive

/-! # Strict opposition to the initial current along both scattering axes -/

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

open LaunchStress
variable (d : BalancedPulse b W S w Λ L F hi rate)


theorem current_value (d : BalancedPulse b W S w Λ L F hi rate) :
    ∀ᵐ z, current₀ d z = electricMap ((J.state w Λ (S (w/Λ))).current z) := by
  have a : ⇑(current₀ d) =ᵐ[volume] injection ∘ fieldCurl (Traces.physical v w Λ) := by
    unfold current₀
    exact MemLp.coeFn_toLp _
  filter_upwards [a] with z i
  exact i.trans (congrArg electricMap (J.physical_source _ d.width d.length z).symm)

theorem current_nonzero (d : BalancedPulse b W S w Λ L F hi rate) : current₀ d ≠ 0 := by
  intro k
  have a := current_value d
  rw [k] at a
  obtain ⟨z,g,h,e⟩ := ((current_occurs d).and_eventually
    (a.and (Lp.coeFn_zero Fiber 2 (volume : Measure Space)))).exists
  exact g (electric_injective (h.symm.trans (e.trans (map_zero electricMap).symm)))

def Opposed (V A : MaxwellGroup.State) : Prop :=
  ∀ᵐ z, ∃ t : ℝ, 0 < t ∧ A z = -(t • V z)

theorem opposed (d : BalancedPulse b W S w Λ L F hi rate) :
    Opposed (current₀ d) (scatter d.profile.data 0) ∧
      Opposed (current₀ d) (scatter d.profile.data 2) := by
  apply eventually_and.mp
  filter_upwards [current_value d,scatter_ae d.profile.data 0,scatter_ae d.profile.data 2]
    with z i g h
  rw [i,g,h]
  have n : 0 ≤ (J.state w Λ (S (w/Λ))).scale z := by
    simp only [Gaps.state,Sources.data,cold]
    positivity
  exact dipoles_oppose d.profile.data z n

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
