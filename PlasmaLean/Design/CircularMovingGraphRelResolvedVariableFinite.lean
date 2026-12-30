/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableObserved

/-! # Existence of a measured finite device with the prescribed interface-contact bound -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Gross.Tree.Kinetic

open Rel.Kernel.Local.Reaction Rel.Transfer
open MeteredRun Conduction Planar.Kinetic
namespace Orbit.Magnetic
open Occupation.Variable
variable {B : Space → Space} {k : Collar B} {R : Measure Book}
    {K C P V σ ρ η ζ ξ Θ H : ℝ} {i : Fin 4} {D U : Set Space} {r : Measurement d}

open Gross.Tree.Kinetic.Joint

variable {T : Set Space} {j : PulseSpecies}

variable {ℓ a₀ N Q H₀ G : ℝ}

namespace Interface
variable {O : Set Space}

theorem finite_devices (v : Device τ β) {c : ℝ} (x : Zone v.a c 1) (y : Zone v.a c 0.9)
    (pe : 0 < ε) (ha : ∀ i, 0 ≤ α i) (goal : 0 < frac) :
    ∃ W u, ∃ J : Gaps (v:=v) u, ∃ M S, Fitted J W M S ∧
      ∃ b : Family J x (Spatial.chargeUnit ε) M 10, Covers b y ∧
        ∃ L₀ > b.Q, ∀ L ≥ L₀, ∀ F ≥ L, ∀ (hi : Rel.Collision.A+7000 ≤ F),
        ∃ K C : ℝ, ∀ᶠ w : ℝ in atTop, ∀ᶠ Λ : ℝ in atTop,
          ∃ d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3),
            ∃ r : Measurement d, ∃ A D R, ObservationDomain v W w Λ A D ∧
            Observed r y D R frac K C := by
  obtain ⟨a,p,j⟩ := clear_layers v
  obtain ⟨a',p',j'⟩ := observation_domain v
  let W := thickening (min a a') (faces v)
  obtain ⟨u,J,M,S,fit,z⟩ := ten_second_balanced v (W:=W) isOpen_thickening
    (self_subset_thickening (lt_min p p') _)
  obtain ⟨b,cover,j₀⟩ := z x y pe
  obtain ⟨L₀,q,j₁⟩ := j₀ α ha
  refine ⟨W,u,J,M,S,fit,b,cover,max 0 L₀,q.trans_le (le_max_right _ _),?_⟩
  intro L l F f hi
  obtain ⟨l₀,l₁⟩ := max_le_iff.mp l

  obtain ⟨K,C,m⟩ := observed b cover pe ha l₀ (q.trans_le l₁) f hi goal
  refine ⟨K,C,?_⟩
  filter_upwards [j₁ L l₁ F f hi,eventually_gt_atTop (0:ℝ)] with w h pw
  filter_upwards [h,m w pw,j W (thickening_mono (min_le_left _ _) _) w,
    j' W (thickening_mono (min_le_right _ _) _) w] with Λ pulse summary clear domain
  obtain ⟨d⟩ := pulse
  obtain ⟨A,D,obs⟩ := domain
  obtain ⟨r,R,k⟩ := summary d clear obs
  exact ⟨d,r,A,D,R,obs,k⟩

end Interface
end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
