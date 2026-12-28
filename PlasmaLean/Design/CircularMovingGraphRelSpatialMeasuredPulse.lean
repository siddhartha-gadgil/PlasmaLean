/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialReadings

/-! # Measured gain on the calibrated family at all large scales -/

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


/-- One plan works for the whole nonempty family at the selected scale.
No loss of a trajectory is allowed in choosing the representatives. -/
def MeasuredAt (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (ε : ℝ) (P : Parameters) (P₀ R N Q L : ℝ) (s : Sensors)
    (rate : Fin 6 → ℝ → ℝ) (W B : Set Space) (lo hi C Λ : ℝ) : Prop :=
  0 < Λ ∧ ∃ p : PulsePlan x y (core v.R v.z) (core v.S v.w) W B lo hi C Λ,
    Nonempty (MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ) ∧
    Function.Surjective (fun r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ => r.run) ∧
    p.Quantified (v := v) H ε P P₀ R N Q L s rate

/-- The reserves and two conventions for the release are read on the
same solution, for any six nonnegative scattering coefficients. -/
def QuantifiedPulse (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (ε : ℝ) (W : Set Space) : Prop :=
  ∃ B, Regular B ∧ closure B ⊆ core v.R v.z ∧ ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧
  ∃ (P : Parameters) (P₀ R N Q : ℝ), Column.Shared x y P.A P₀ ∧
    P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧ 0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧
    ∃ d : 0 ≤ P.A+10*N, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ᶠ L : ℝ in atTop, Q < L ∧ ∃ C, ∀ F ≥ L, ∀ hF : Rel.Collision.A+7000 ≤ F,
    ∀ᶠ Λ : ℝ in atTop, MeasuredAt v H x y ε P P₀ R N Q L
      (Sensors.radial _ d F hF) (fun i s => α i/s^3) W B lo hi C Λ

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₀ C₁ : ℝ}


theorem OperatingPulse.measured (op : OperatingPulse v H x y ε W) (ha : a.Sharp)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁) :
    QuantifiedPulse v H x y ε W := by
  obtain ⟨B,b,ba,lo,hi,pc,lh,P,P₀,R,N,Q,k,hc,hq,hp,p₀,hr,hn,pq,d,m⟩ := op
  obtain ⟨g,h⟩ := matching_geometry v.dom.oi v.dom.oo v.dom.co v.nested
    ⟨_,wall.pressure.2.1⟩ (fun e => v.dom.co.ne_univ (by rw [e,closure_univ]))
  have p := g.pos
  have u := g.inner
  have w := g.outer
  rw [h.total] at p
  rw [h.fraction] at u w
  refine ⟨B,b,ba,lo,hi,pc,lh,P,P₀,R,N,Q,k,hc,hq,hp,p₀,hr,hn,pq,d,?_⟩
  intro α pos
  filter_upwards [m α pos] with L h
  obtain ⟨q,C,j⟩ := h
  have t := accurate_plans (x:=x) (y:=y) ha
    (regular_core v.dom.inner v.dom.ci) (regular_core v.dom.outer v.dom.co) b ba
    v.dom.nested (by simpa using (lt_div_iff₀ p).mp u) ((div_lt_one p).mp w) wall.wall.op pc hi C
  refine ⟨q,C,fun F fl hf => ?_⟩
  filter_upwards [t,j F fl hf] with Λ acc trial
  obtain ⟨pl,plan,live,onto,r⟩ := trial
  exact ⟨pl,plan,live,onto,PulsePlan.Accurate.quantified (ha:=ha) (p:=plan) (acc plan) r⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
