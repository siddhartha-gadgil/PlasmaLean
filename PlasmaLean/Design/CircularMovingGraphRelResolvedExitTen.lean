/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitControls
public import PlasmaLean.Design.CircularMovingGraphRelResolvedGrossTen

/-! # Ten-second pulse with separate gross crossing and first-exit budgets -/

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

open Gross.Clock Gross.Cone
variable {D : Set Space}

/-- The two gross thresholds and the scalar first-exit fraction may be
chosen independently. All three are achieved by the same solution. -/
theorem ten_second_exits (v : Device τ β) :
    ∃ U : Space, ∃ δ : ℝ, v.Fits U δ ∧
    ∃ ρ > (0:ℝ), ∀ W ⊆ thickening ρ (faces v), IsOpen W → faces v ⊆ W →
    ∃ u : Traces v, ∃ J : Gaps u, ∃ M : ℝ, ∃ S : ℝ → Ray.MatrixField,
      Fitted J W M S ∧
      ∀ {c : ℝ} (x : Zone v.a c 1) (y : Zone v.a c 0.9) {ε : ℝ}, 0 < ε →
      ∃ b : Family J x (chargeUnit ε) M 10, Covers b y ∧
      ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∃ L₀ > b.Q, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      ∃ K C : ℝ, 0 ≤ K ∧ 0 < C ∧ ∀ᶠ w in atTop,
      ∀ l ∈ Ioc (0:ℝ) δ, ∀ frac > (0:ℝ), ∀ joules > (0:ℝ),
      ∀ loss > (0:ℝ), ∀ᶠ Λ in atTop,
        ∃ d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3),
          ∃ r : Measurement d, Measured r y K C ∧ r.Survey l frac joules ∧
            ∃ D, r.ExitControl D l loss := by
  obtain ⟨U,δ,fit,ρ,p,t⟩ := ten_second_crossings v
  obtain ⟨e,pe,j⟩ := observation_domain v
  refine ⟨U,δ,fit,min ρ e,lt_min p pe,?_⟩
  intro W a o i
  obtain ⟨u,J,M,S,h,q⟩ := t W (a.trans (thickening_mono (min_le_left _ _) _)) o i
  have rW := j W (a.trans (thickening_mono (min_le_right _ _) _))
  refine ⟨u,J,M,S,h,?_⟩
  intro c x y ε pε
  obtain ⟨b,k,g⟩ := q x y pε
  refine ⟨b,k,?_⟩
  intro α ha
  obtain ⟨L₀,l,f⟩ := g α ha
  refine ⟨L₀,l,?_⟩
  intro L pL F pF hi
  obtain ⟨K,C,p,q,m⟩ := f L pL F pF hi
  refine ⟨K,C,p,q,?_⟩
  filter_upwards [m] with w n l pl frac pn joules pj loss pf
  filter_upwards [n l pl frac pn joules pj,rW w,v.exit_size pf,
    eventually_ge_atTop (30/(loss*l))] with Λ v₀ a u g
  obtain ⟨d,r,s,t⟩ := v₀
  obtain ⟨A,D,k⟩ := a
  exact ⟨d,r,s,t,D,r.exit_control s.preserved k pl.1 pf u g⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
