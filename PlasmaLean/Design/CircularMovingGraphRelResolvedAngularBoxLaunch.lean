/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMeasuredTen
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularBoxMeasured

/-! # One measured profile with the rate vector quantified last -/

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

/-- Assemble all rates on the same launch profile, keeping the scale, sensor
window and stress fixed as well. The time evolutions may depend on the rate. -/
theorem Fitted.instrumented_on (fit : Fitted J W M S)
    (tori : ∀ w : ℝ, ∀ᶠ Λ in atTop, ToriClear v W w Λ)
    (ql : b.Q < L) (lf : L ≤ F) (hi : Rel.Collision.A+7000 ≤ F)
    (A : (Fin 6 → ℝ) → Prop)
    (flow : ∀ᶠ w in atTop, ∀ᶠ Λ in atTop, ∃ pw : 0 < w, ∃ pl : 0 < Λ,
      ∀ T, Correction J (w/Λ) M T →
        Nonempty (Profile J x (chargeUnit ε) w Λ b.Rₘ b.C b.K b.D T) ∧
        ∀ a : Profile J x (chargeUnit ε) w Λ b.Rₘ b.C b.K b.D T,
        ∀ α : Fin 6 → ℝ, A α →
        Nonempty (Solution v pw pl (chargeUnit ε) 10 (by norm_num) b.P b.P₀ b.R b.N b.Q L
          (Sensors.radial _ b.box F hi) (fun i t => α i/t^3) a.data.total 10))
    {K C : ℝ}
    (meter : ∀ w : ℝ, 0 < w → ∀ᶠ Λ : ℝ in atTop, ∀ {α : Fin 6 → ℝ}, A α →
      ∀ {W S} (d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)),
      ToriClear v W w Λ → ∃ r : Measurement d, Measured r y K C) :
    ∀ᶠ w in atTop, ∀ᶠ Λ in atTop,
      ∃ a : Profile J x (chargeUnit ε) w Λ b.Rₘ b.C b.K b.D (S (w/Λ)),
      ∀ α : Fin 6 → ℝ, A α →
      ∃ d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3),
        d.profile = a ∧ ∃ r : Measurement d, Measured r y K C := by
  filter_upwards [flow,eventually_gt_atTop (0:ℝ)] with w f pw
  filter_upwards [f,fit.ready w pw,eventually_ge_atTop w,tori w,meter w pw] with Λ s g thin o m
  obtain ⟨p,l,z⟩ := s
  obtain ⟨_,corr,j⟩ := g
  obtain ⟨⟨a⟩,k⟩ := z _ corr
  refine ⟨a,?_⟩
  intro α ha
  obtain ⟨sol⟩ := k a α ha
  let d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3) :=
    ⟨p,l,thin,ql,lf,corr,a,j x b.positive.2.2.2.1 a.result,sol⟩
  exact ⟨d,rfl,m ha d o⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
