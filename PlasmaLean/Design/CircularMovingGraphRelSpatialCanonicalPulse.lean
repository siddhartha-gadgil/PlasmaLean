/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialCanonicalTransfer

/-! # Canonical launch and calibrated gain at all sufficiently large scales -/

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

/-- The same quantitative pulse with the initial fields fixed pointwise
for every trajectory and every simultaneous choice of cells. -/
def CanonicalPulse (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (ε : ℝ) (W : Set Space) : Prop :=
  ∃ B, Regular B ∧ closure B ⊆ core v.R v.z ∧ ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧
  ∃ (P : Parameters) (P₀ R N Q : ℝ), Column.Shared x y P.A P₀ ∧
    P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧ 0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧
    ∃ d : 0 ≤ P.A+10*N, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ᶠ L : ℝ in atTop, Q < L ∧ ∃ C, ∀ F ≥ L, ∀ hF : Rel.Collision.A+7000 ≤ F,
    ∀ᶠ Λ : ℝ in atTop, CanonicalAt v H x y ε P P₀ R N Q L
      (Sensors.radial _ d F hF) (fun i s => α i/s^3) W B lo hi C Λ

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₀ C₁ : ℝ}

theorem CanonicalPulse.quantified (op : CanonicalPulse v H x y ε W) :
    QuantifiedPulse v H x y ε W := by
  obtain ⟨B,b,ba,lo,hi,pc,lh,P,P₀,R,N,Q,k,hc,hq,hp,p₀,hr,hn,pq,d,m⟩ := op
  refine ⟨B,b,ba,lo,hi,pc,lh,P,P₀,R,N,Q,k,hc,hq,hp,p₀,hr,hn,pq,d,?_⟩
  intro α pos
  filter_upwards [m α pos] with L h
  obtain ⟨q,C,j⟩ := h
  exact ⟨q,C,fun F fl hf => (j F fl hf).mono fun _ r => r.1⟩

/-- The wall, pulse, and microscopic parameters are unchanged. Select a
uniform ceiling that also controls the specified magnetic field at every
initial point, then choose one plan for that ceiling. -/
theorem QuantifiedPulse.canonical (op : QuantifiedPulse v H x y ε W) (ha : a.Sharp)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (bd : LaunchCap.Bounds v H C₀) (mh : Measurable H) (he : 0 < ε)
    (test : SI.KineticTest x y (core v.R v.z) (core v.S v.w) W (SI.light*13)) :
    CanonicalPulse v H x y ε W := by
  obtain ⟨_,_,_,_,_,_,_,P,P₀,R,N,Q,k,hc,hq,hp,p₀,hr,hn,pq,d,m⟩ := op
  obtain ⟨B,b,ba,lo,hi,pc,lh,plans⟩ := pulse_plans test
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
  obtain ⟨q,_,j⟩ := h
  let rate (i : Fin 6) (v : ℝ) := α i / v^3
  have meas (i) : Measurable (rate i) := by unfold rate; fun_prop
  have sg (D : ℝ) := (SheetRun.cube_rates pos (show rate = _ from rfl) D).2.2
  obtain ⟨C,caps⟩ := CompleteRun.canonical_operation bd wall mh q meas sg P N d he hc hq x y
  have t := accurate_plans (x:=x) (y:=y) ha
    (regular_core v.dom.inner v.dom.ci) (regular_core v.dom.outer v.dom.co) b ba
    v.dom.nested (by simpa using (lt_div_iff₀ p).mp u) ((div_lt_one p).mp w) wall.wall.op pc hi C
  refine ⟨q,C,fun F fl hf => ?_⟩
  filter_upwards [t,j F fl hf,plans C,caps] with Λ acc trial geom rep
  obtain ⟨p⟩ := geom
  apply CanonicalTransfer.measured (p:=p) (ha:=ha) _ trial (acc p)
  intro D e
  obtain ⟨σ,cert,hE,hB,valid⟩ := rep e.run e.cells e.traces _ _ W 13 e.clear
  exact ⟨⟨e.run,e.cells,e.traces,e.clear,σ,cert,valid⟩,⟨hE,hB⟩,rfl,rfl⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
