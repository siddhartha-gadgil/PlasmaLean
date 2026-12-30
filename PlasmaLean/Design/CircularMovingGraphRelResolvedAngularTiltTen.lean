/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedUniformTen
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltMeasured
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltBudget
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularBoxPerformance

/-! # One instrumented device for arbitrary nonnegative angular rates -/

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

theorem Fitted.instrumented_all (supply : Pulse.Retarded.Tilt.Supplies) (h : Fitted J W M S)
    (tori : ∀ w : ℝ, ∀ᶠ Λ in atTop, ToriClear v W w Λ)
    (cover : Covers b y) (pe : 0 < ε) :
    ∃ L₀ > b.Q, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      ∃ K C : ℝ, 0 ≤ K ∧ 0 < C ∧
    ∀ᶠ w in atTop, ∀ᶠ Λ in atTop,
      ∃ a : Profile J x (chargeUnit ε) w Λ b.Rₘ b.C b.K b.D (S (w/Λ)),
      ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∃ d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3),
        d.profile = a ∧ ∃ r : Measurement d, Measured r y K C := by
  obtain ⟨_,bd⟩ := v.cap
  obtain ⟨_,_,_,_,_,_,_,hq,hc⟩ := b.compatible
  have pq : 1 ≤ b.Q :=
    (show (1:ℝ) ≤ 215000 by norm_num).trans ((le_max_left _ _).trans hc)
  have budget := common_all supply bd (by norm_num : (0:ℝ) < 10) pq hq b.box (chargeUnit ε) b.R
  obtain ⟨L₀,k,f⟩ := b.uniform_continuation (by norm_num)
    (rates:=fun α => ∀ i, 0 ≤ α i) (fun _ ha => ha) bd pq budget
  refine ⟨L₀,k,?_⟩
  intro L l F j hi
  obtain ⟨K,C,p,q,g⟩ := Resolved.measured_on b cover (fun _ ha => ha) bd budget (k.trans_le l) j hi
  exact ⟨K,C,p,q,h.instrumented_on tori (k.trans_le l) j hi
    (fun α => ∀ i, 0 ≤ α i) (f L l F j hi (b.limits (charge_pos pe) (k.le.trans l) hi)) g⟩

open MeteredRun Column Rel.Kernel.Local.Reaction Stress

/-- The angular strengths are chosen after the launch, length and measurement budgets.
The cutoff and both length thresholds precede all six strengths, including zero. -/
theorem ten_second_performance_all (supply : Pulse.Retarded.Tilt.Supplies) (v : Device τ β) :
    ∃ ρ > (0:ℝ), ∀ W ⊆ thickening ρ (faces v), IsOpen W → faces v ⊆ W →
    ∃ u : Traces v, ∃ J : Gaps u, ∃ M : ℝ, ∃ S : ℝ → Ray.MatrixField,
      Fitted J W M S ∧
      ∀ {c : ℝ} (x : Zone v.a c 1) (y : Zone v.a c 0.9) {ε : ℝ}, 0 < ε →
      ∃ b : Family J x (chargeUnit ε) M 10, Covers b y ∧
      ∃ L₀ > b.Q, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      ∃ K C₁ C : ℝ, 0 ≤ K ∧ 0 < C₁ ∧ 0 < C ∧
      ∀ᶠ w in atTop, ∃ E B Z R : ℝ, ∀ᶠ Λ in atTop,
      ∃ a : Profile J x (chargeUnit ε) w Λ b.Rₘ b.C b.K b.D (S (w/Λ)),
      ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∃ d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3),
        d.profile = a ∧ ∃ r : Measurement d, Measured r y K C₁ ∧
          Onset.UniformElectricLaw d ∧ Performance r y (C*(w+14)) E B Z R := by
  obtain ⟨ρ,p,tori⟩ := clear_layers v
  refine ⟨ρ,p,?_⟩
  intro W s o i
  obtain ⟨u,J,M,S,h,_⟩ := ten_second_balanced v o i
  refine ⟨u,J,M,S,h,?_⟩
  intro c x y ε pe
  obtain ⟨b,g⟩ := cover J x y (charge_pos pe) M
  refine ⟨b,g,?_⟩
  obtain ⟨L₀,q,j⟩ := h.instrumented_all supply (tori W s) g pe
  refine ⟨L₀,q,?_⟩
  intro L l F m hi
  obtain ⟨K,C₁,pK,p₁,n⟩ := j L l F m hi
  obtain ⟨C,pC,r⟩ := performance_on g pe (q.trans_le l) m hi
    (fun α => ∀ i, 0 ≤ α i) (fun _ ha => ha) n
  exact ⟨K,C₁,C,pK,p₁,pC,r⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
