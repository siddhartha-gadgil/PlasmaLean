/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDeviceRecord

/-! # All prescribed large-scale tests with a common observation and surveyed regions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace


namespace Device

variable {τ b c ε : ℝ} (d : Device τ b)

/-- Prescribed geometric conditions are realized by probes chosen before
the kinetic solution. -/
def Survey (x : Zone d.a c 1) (y : Zone d.a c 0.9) (criterion : ℝ → Set Space → (ℝ → Set Space) → Prop) : Prop :=
  ∃ B, Regular B ∧ closure B ⊆ core d.v.R d.v.z ∧ ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧
    ∀ C : ℝ, ∀ᶠ Λ : ℝ in atTop, ∃ p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ,
      criterion Λ p.E p.U

/-- The test parameters are fixed before choosing the six collision
coefficients, and all error constants before the sensors and scale. -/
def Operating (x : Zone d.a c 1) (y : Zone d.a c 0.9) (ε : ℝ)
    (criterion : ℝ → Set Space → (ℝ → Set Space) → Prop) : Prop :=
  ∃ B, Regular B ∧ closure B ⊆ core d.v.R d.v.z ∧ ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧
  ∃ (P : Parameters) (P₀ R N Q : ℝ), Column.Shared x y P.A P₀ ∧
    P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧ 0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧
    ∃ u : 0 ≤ P.A+10*N, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ᶠ L : ℝ in atTop, Q < L ∧
    ∃ C E₀ B₀ Z F : ℝ, 0 ≤ E₀ ∧ 0 ≤ B₀ ∧ 0 ≤ Z ∧ 0 ≤ F ∧
    ∀ S ≥ L, ∀ hS : Rel.Collision.A+7000 ≤ S, ∀ᶠ Λ : ℝ in atTop,
      d.Observations x y ε P P₀ R N Q L (Sensors.radial _ u S hS) α B lo hi C Λ E₀ B₀ Z F
        (fun p => criterion Λ p.E p.U)

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {criterion : ℝ → Set Space → (ℝ → Set Space) → Prop}
    {B : Set Space} {lo hi : ℝ}

theorem operating (he : 0 < ε) (survey : d.Survey x y criterion) :
    d.Operating x y ε criterion := by
  obtain ⟨B,b,ba,lo,hi,pc,lh,plans⟩ := survey
  obtain ⟨_,_,_,_,_,_,_,P,P₀,R,N,Q,k,hc,hq,hp,p₀,hr,hn,pq,u,m⟩ :=
    ((d.trials x y).2.2 ε he).2.quantified
  obtain ⟨_,bd⟩ := d.cap
  have mh := d.field_continuous.measurable
  obtain ⟨g,h⟩ := matching_geometry d.v.dom.oi d.v.dom.oo d.v.dom.co d.v.nested
    ⟨_,d.wall.pressure.2.1⟩ (fun e => d.v.dom.co.ne_univ (by rw [e,closure_univ]))
  have a := g.pos
  have left := g.inner
  have right := g.outer
  rw [h.total] at a
  rw [h.fraction] at left right
  have deep := (tendsto_id.const_mul_atTop light_pos).eventually d.pair.eventually_clear
  refine ⟨B,b,ba,lo,hi,pc,lh,P,P₀,R,N,Q,k,hc,hq,hp,p₀,hr,hn,pq,u,?_⟩
  intro α pos
  filter_upwards [m α pos] with L h
  obtain ⟨q,_,j⟩ := h
  let rate (i : Fin 6) (v : ℝ) := α i / v^3
  have meas (i) : Measurable (rate i) := by unfold rate; fun_prop
  have sg (D : ℝ) := (SheetRun.cube_rates pos (show rate = _ from rfl) D).2.2
  obtain ⟨C,caps⟩ := undisturbed_transfer bd d.wall mh q meas sg P N u he hc hq x y
  obtain ⟨E₀,B₀,Z,pe,pb,pz,bounds⟩ := MeteredRun.uniform d.wall bd mh q meas (sg L) P N ε b ba
  obtain ⟨F,pf,force⟩ := uniform_force d.wall he bd mh q meas (sg L) P N b ba
  have t := accurate_plans (x:=x) (y:=y) d.sharp
    (regular_core d.v.dom.inner d.v.dom.ci) (regular_core d.v.dom.outer d.v.dom.co) b ba
    d.v.dom.nested (by simpa using (lt_div_iff₀ a).mp left) ((div_lt_one a).mp right)
    d.wall.wall.op pc hi C
  refine ⟨q,C,E₀,B₀,Z,F,pe,pb,pz,pf,fun S sl hs => ?_⟩
  filter_upwards [t,j S sl hs,plans C,caps,d.wall.separated,deep,bounds,force]
    with Λ acc trial geom rep sep cl bound w
  obtain ⟨p,gp⟩ := geom
  exact d.observe he pos sep cl trial (p:=p) gp (acc p) rep (fun r => bound r) (fun r => w r)

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
