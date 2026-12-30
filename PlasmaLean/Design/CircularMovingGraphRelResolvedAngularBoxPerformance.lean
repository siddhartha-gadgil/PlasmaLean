/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPerformanceTen
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularBoxLaunch
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSkewLaw

/-! # Uniform performance and electric response with a single profile -/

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

open MeteredRun Column Rel.Kernel.Local.Reaction Stress

/-- The comparison costs and power, force and gain budgets hold uniformly
on any collection of nonnegative rate vectors sharing a measurement bound. -/
theorem performance_on (cover : Covers b y) (pe : 0 < ε)
    (ql : b.Q < L) (lf : L ≤ F) (hi : Rel.Collision.A+7000 ≤ F)
    (A : (Fin 6 → ℝ) → Prop) (pos : ∀ α, A α → ∀ i, 0 ≤ α i)
    {K C₁ : ℝ}
    (measure :
    ∀ᶠ w in atTop, ∀ᶠ Λ in atTop,
      ∃ a : Profile J x (chargeUnit ε) w Λ b.Rₘ b.C b.K b.D (S (w/Λ)),
      ∀ α : Fin 6 → ℝ, A α →
      ∃ d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3),
        d.profile = a ∧ ∃ r : Measurement d, Measured r y K C₁) :
    ∃ C > (0:ℝ), ∀ᶠ w in atTop, ∃ E B Z R : ℝ, ∀ᶠ Λ in atTop,
      ∃ a : Profile J x (chargeUnit ε) w Λ b.Rₘ b.C b.K b.D (S (w/Λ)),
      ∀ α : Fin 6 → ℝ, A α →
      ∃ d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3),
        d.profile = a ∧ ∃ r : Measurement d, Measured r y K C₁ ∧
          Onset.UniformElectricLaw d ∧ Performance r y (C*(w+14)) E B Z R := by
  obtain ⟨z⟩ := radials b cover ql lf hi
  obtain ⟨C,pC,r⟩ := performance z pe K
  refine ⟨C,pC,?_⟩
  filter_upwards [measure,eventually_gt_atTop (0:ℝ)] with w m pw
  obtain ⟨E,B,Z,R,h⟩ := r w pw
  refine ⟨E,B,Z,R,?_⟩
  filter_upwards [m,h] with Λ e f
  obtain ⟨a,g⟩ := e
  refine ⟨a,?_⟩
  intro α ha
  have p := pos α ha
  obtain ⟨d,eq,r,t⟩ := g α ha
  exact ⟨d,eq,r,t,Onset.uniform_electric_law r p,f (SheetRun.cube_rates p rfl L).2.2 t.fields⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
