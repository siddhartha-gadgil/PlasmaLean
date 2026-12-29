/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMeasured

/-! # A measured broad-layer experiment on the given geometry -/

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

open Contract

theorem Measured.laws {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
    {r : Measurement d} {C : ℝ} (m : Measured r y K C)
    (pe : 0 < ε) (ha : ∀ i, 0 ≤ α i) :
    let D := SI.light*Λ
    let f := fun t x z => Operation.restore r.cells t x z
    Dilute.ReactionLaw.Six (Dilation.back D ⁻¹' v.W) 1 v.a.p b.P f r.system.E r.system.B α ∧
    Dilute.ReactionLaw.readings 1 v.a.p b.P f = r.input.powers ∧
    Cuts.Gauss (Dilation.back D ⁻¹' v.W) 10 ε r.input.state.charge r.system.E ∧
    Every.EnergyBalance v.a.p b.P r.cells d.profile.data.total
      (field v d.width d.length) (v.H ∘ Dilation.back Λ) d.evolution.J ∧
    ∀ t ∈ Icc (0:ℝ) 10, ∀ φ ψ : ℝ,
      EmbeddedCurrentFreeTransform (permeability ε) (r.system.B t)
        {⟨D • v.pair.R,D • v.pair.z,v.u₁.ι,φ⟩,
         ⟨D • v.pair.S,D • v.pair.w,v.u₂.ι,ψ⟩} 0 (1/3) := by
  obtain ⟨i,j⟩ := r.six ha
  exact ⟨i,j,r.gauss pe ha,r.energy ha,fun t _ => m.fields.transform pe m.preserved.clear t⟩


theorem Fitted.instrumented (h : Fitted J W M S)
    (tori : ∀ w : ℝ, ∀ᶠ Λ in atTop, ToriClear v W w Λ)
    (cover : Covers b y) (pe : 0 < ε) (ha : ∀ i, 0 ≤ α i) :
    ∃ L₀ > b.Q, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      ∃ K C : ℝ, 0 ≤ K ∧ 0 < C ∧ ∀ᶠ w in atTop, ∀ᶠ Λ in atTop,
        ∃ d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3),
          ∃ r : Measurement d, Measured r y K C := by
  obtain ⟨L₀,k,f⟩ := h.ten_seconds b (charge_pos pe) ha
  refine ⟨L₀,k,?_⟩
  intro L l F j hi
  obtain ⟨K,C,p,q,g⟩ := Resolved.measured b cover ha (k.trans_le l) j hi
  refine ⟨K,C,p,q,?_⟩
  filter_upwards [f L l F j hi,eventually_gt_atTop (0:ℝ)] with w u hw
  filter_upwards [u,tori w,g w hw] with Λ s a m
  obtain ⟨d⟩ := s
  exact ⟨d,m d a⟩

/-- The complete measurement uses the same solution and holds also at
the two time endpoints. The two field representatives agree pointwise
on the protected tori, even though the field evolution is in L². -/
theorem ten_second_measured (v : Device τ β) :
    ∃ ρ > (0:ℝ), ∀ W ⊆ thickening ρ (faces v), IsOpen W → faces v ⊆ W →
    ∃ u : Traces v, ∃ J : Gaps u, ∃ M : ℝ, ∃ S : ℝ → Ray.MatrixField,
      Fitted J W M S ∧
      ∀ {c : ℝ} (x : Zone v.a c 1) (y : Zone v.a c 0.9) {ε : ℝ}, 0 < ε →
      ∃ b : Family J x (chargeUnit ε) M 10, Covers b y ∧
      ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∃ L₀ > b.Q, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      ∃ K C : ℝ, 0 ≤ K ∧ 0 < C ∧ ∀ᶠ w in atTop, ∀ᶠ Λ in atTop,
        ∃ d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3),
          ∃ r : Measurement d, Measured r y K C := by
  obtain ⟨ρ,p,tori⟩ := clear_layers v
  refine ⟨ρ,p,?_⟩
  intro W s o i
  obtain ⟨u,J,M,S,h,_⟩ := ten_second_balanced v o i
  refine ⟨u,J,M,S,h,?_⟩
  intro c x y ε pe
  obtain ⟨b,g⟩ := cover J x y (charge_pos pe) M
  exact ⟨b,g,fun _ ha => h.instrumented (tori W s) g pe ha⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
