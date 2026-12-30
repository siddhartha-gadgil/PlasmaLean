/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTestRelative
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTestTolerance

/-! # Robust relative gap on a common five-exposure grid -/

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

def Varies (F : ℝ → ℝ) (t η : ℝ) :=
  ∀ r : ℝ, ∃ s, Five t s ∧ η*r < |F s-r|

theorem robust (d : BalancedPulse b W S w Λ L F hi rate) (p : 0 < ε) (q : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, ∃ η ∈ Ioo (0:ℝ) 1,
    ∃ ρ : ℝ → ℝ, (∀ s, 0 < ρ s) ∧ ∀ G : ℝ → MaxwellGroup.State,
      (∀ s, Five t s → ‖G s-limitField d s‖ ≤ ρ s) →
      Varies (fun s => ‖G s‖^2) t η ∧
      ∀ D : Set Space, Sensor.rim v w Λ δ ⊆ D → ∀ E : Space, ‖E‖ = 1 →
        Varies (fun s => ‖Sensor.probe D E (G s)‖^2) t η := by
  filter_upwards [intensity_gap d p q] with t z
  obtain ⟨a,k,l,m⟩ := z
  obtain ⟨η,e,f⟩ := five_relative (sq_nonneg ‖limitField d t‖) k
  choose ρ j b using fun s => square_tolerance (limitField d s)
    (show 0 < a/4 by positivity)
  refine ⟨η,e,ρ,j,?_⟩
  intro G u
  have w := fun s h => b s (G s) (u s h)
  refine ⟨f le_rfl l (fun s h => (w s h).1),?_⟩
  intro D g E i
  have n := clm_norm (Relaxation.probe_cap D i) (limitField d t)
  exact f (pow_le_pow_left₀ (norm_nonneg _) n 2) (m D g E i)
    (fun s h => (w s h).2 D E i)

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
