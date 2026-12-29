/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedFitted
public import PlasmaLean.Design.CircularMovingGraphRelResolvedTen

/-! # Exact matching of the balanced launch and the full weak pulse -/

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


/-- All fields refer to the very same profile. The phase density is a
smooth representative at launch. The later evolution obeys the kinetic
and Maxwell laws weakly, with the energy identities for these data. -/
structure BalancedPulse (b : Family J x e M 10) (W : Set Space)
    (S : ℝ → Ray.MatrixField) (w Λ L F : ℝ) (hi : Rel.Collision.A+7000 ≤ F)
    (rate : Fin 6 → ℝ → ℝ) where
  width : 0 < w
  length : 0 < Λ
  thin : w ≤ Λ
  room : b.Q < L
  gate : L ≤ F
  stress : Correction J (w/Λ) M (S (w/Λ))
  profile : Profile J x e w Λ b.Rₘ b.C b.K b.D (S (w/Λ))
  initial : LaunchStress.Initial v x W e w Λ b.Rₘ (b.C*b.K) b.D M
    (launch x e (J.state w Λ (S (w/Λ))))
  evolution : Solution v width length e 10 (by norm_num) b.P b.P₀ b.R b.N b.Q L
    (Sensors.radial _ b.box F hi) rate profile.data.total 10

variable {b : Family J x e M 10}

theorem BalancedPulse.matching (d : BalancedPulse b W S w Λ L F hi rate) :
    (∀ᵐ p ∂Flight.Species.ν, d.profile.data.total p = launch x e (J.state w Λ (S (w/Λ))) p) ∧
    (∀ᵐ y, field v d.width d.length y = MaxwellGroup.magnetic (Traces.physical v w Λ y)) ∧
    ∀ y, LaunchStress.magnetic v w Λ y =
      Traces.physical v w Λ y + (v.H ∘ Dilation.back Λ) y :=
  ⟨d.profile.data.law,field_ae v d.width d.length,fun _ => rfl⟩

theorem Fitted.follow (d : Fitted J W M S) (ql : b.Q < L) (fl : L ≤ F)
    (g : b.Evolves (by norm_num) L F hi rate) :
    ∀ᶠ w in atTop, ∀ᶠ Λ in atTop, Nonempty (BalancedPulse b W S w Λ L F hi rate) := by
  filter_upwards [g,eventually_gt_atTop (0:ℝ)] with w h pw
  filter_upwards [h,d.ready w pw,eventually_ge_atTop w] with Λ t s thin
  obtain ⟨p,l,y⟩ := t
  obtain ⟨_,corr,z⟩ := s
  obtain ⟨⟨a⟩,f⟩ := y _ corr
  obtain ⟨sol⟩ := f a
  exact ⟨⟨p,l,thin,ql,fl,corr,a,z x b.positive.2.2.2.1 a.result,sol⟩⟩

/-- The momentum gate is fixed before both length scales. -/
theorem Fitted.ten_seconds (d : Fitted J W M S) (b : Family J x e M 10)
    (pe : 0 < e) {α : Fin 6 → ℝ} (ha : ∀ i, 0 ≤ α i) :
    ∃ L₀ > b.Q, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      ∀ᶠ w in atTop, ∀ᶠ Λ in atTop,
        Nonempty (BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)) := by
  obtain ⟨L₀,k,t⟩ := b.ten_seconds pe ha
  exact ⟨L₀,k,fun L l F f hi => d.follow (k.trans_le l) f (t L l F f hi)⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
