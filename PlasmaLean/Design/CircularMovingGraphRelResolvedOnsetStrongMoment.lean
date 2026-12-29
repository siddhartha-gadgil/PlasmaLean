/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetContribution

/-! # Strong convergence after taking the singular angular current moment -/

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
variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {k : Mode} {i : Fin 6}

variable {β' : Fin 6 → ℝ}
include l

theorem contribution_int (nk : k ≠ .scalar) (pβ : ∀ i, 0 ≤ β' i)
    (h : 0 ≤ t) (x : Space) : Integrable (contribution Z q Y k β' t x) Species.μ := by
  obtain ⟨g,i,j⟩ := contribution_bound l nk pβ
  exact i.mono' (contribution_meas l k β' t).of_uncurry_left.aestronglyMeasurable
    (ae_of_all _ (j t h x))

theorem strong (nk : k ≠ .scalar) (pβ : ∀ i, 0 ≤ β' i) :
    ∃ U : ℝ → MaxwellGroup.State,
      (∀ t : ℝ, 0 ≤ t → ∀ᵐ x, U t x = ∫ p, contribution Z q Y k β' t x p ∂Species.μ) ∧
      Tendsto U (𝓝[>] 0) (𝓝 (U 0)) := by
  obtain ⟨g,i,j⟩ := contribution_bound l nk pβ
  obtain ⟨A,_,h⟩ := piece_ball l
  apply velocity_limit (R:=A) (contribution_meas l k β') i j
  · intro t x p s
    have z : piece Z q Y k p.1 x p.2 = 0 := by
      by_contra e
      exact s.not_ge (h _ _ _ _ e).1
    rw [contribution,z,mul_zero,zero_smul]
  intro x p
  simp only [contribution,show ∀ b : ℝ, decayRate b 0 = -b from fun b => by simp [decayRate] ]
  exact ((decay_limit _).mul_const _).smul_const _

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
