/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialWallMeasured

/-! # A calibrated pulse with the isolated wall dynamics -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open scoped NNReal

/-- The wall is separated once and for all at the same dilation as the
observation. A second plant assumption is unnecessary for this network. -/
def PassivePulse (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (ε : ℝ) (W : Set Space) : Prop :=
  ∃ B, Regular B ∧ closure B ⊆ core v.R v.z ∧ ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧
  ∃ (P : Parameters) (P₀ R N Q : ℝ), Column.Shared x y P.A P₀ ∧
    P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧ 0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧
    ∃ d : 0 ≤ P.A+10*N, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ᶠ L : ℝ in atTop, Q < L ∧ ∃ C, ∀ F ≥ L, ∀ hF : Rel.Collision.A+7000 ≤ F,
    ∀ᶠ Λ : ℝ in atTop, WallSeparated v W Λ ∧
      CanonicalAt v H x y ε P P₀ R N Q L
        (Sensors.radial _ d F hF) (fun i s => α i/s^3) W B lo hi C Λ ∧
      ∀ draw : ℝ≥0, PassiveAt v H x y ε P P₀ R N Q L
        (Sensors.radial _ d F hF) (fun i s => α i/s^3) W B lo hi C Λ draw

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₀ C₁ : ℝ}

/-- The canonical operating construction already allows all separations
used by the passive model. Its grid and uniform bounds are unchanged. -/
theorem CanonicalPulse.passive (op : CanonicalPulse v H x y ε W)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁) :
    PassivePulse v H x y ε W := by
  obtain ⟨B,b,ba,lo,hi,pc,lh,P,P₀,R,N,Q,k,hc,hq,hp,p₀,hr,hn,pq,d,m⟩ := op
  refine ⟨B,b,ba,lo,hi,pc,lh,P,P₀,R,N,Q,k,hc,hq,hp,p₀,hr,hn,pq,d,?_⟩
  intro α pos
  filter_upwards [m α pos] with L h
  obtain ⟨q,C,j⟩ := h
  refine ⟨q,C,fun F fl hf => ?_⟩
  filter_upwards [wall.separated,j F fl hf] with Λ sep z
  exact ⟨sep,z,z.passive wall sep⟩

/-- Dropping the wall readout gives the original canonical pulse. -/
theorem PassivePulse.canonical (op : PassivePulse v H x y ε W) :
    CanonicalPulse v H x y ε W := by
  obtain ⟨B,b,ba,lo,hi,pc,lh,P,P₀,R,N,Q,k,hc,hq,hp,p₀,hr,hn,pq,d,m⟩ := op
  refine ⟨B,b,ba,lo,hi,pc,lh,P,P₀,R,N,Q,k,hc,hq,hp,p₀,hr,hn,pq,d,?_⟩
  intro α pos
  filter_upwards [m α pos] with L h
  obtain ⟨q,C,j⟩ := h
  exact ⟨q,C,fun F fl hf => (j F fl hf).mono fun _ r => r.2.1⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
