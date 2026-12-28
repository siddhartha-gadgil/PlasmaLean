/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPerturbRecords

/-! # Uniform protection, operation and wall accounting on the collar family -/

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

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {criterion : ℝ → Set Space → (ℝ → Set Space) → Prop}
    {B : Set Space} {lo hi : ℝ}

theorem robust_operation (burn : d.RobustBurn) (he : 0 < ε) (survey : d.Survey x y criterion) :
    d.RobustOperation x y ε criterion := by
  obtain ⟨_,_,_,_,_,_,_,P,P₀,R,N,Q,k,hc,hq,hp,p₀,hr,hn,pq,u,m⟩ :=
    d.collar_pulse burn he survey
  obtain ⟨B,b,ba,lo,hi,pc,lh,plans⟩ := survey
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
  obtain ⟨tol,pt,dt,w⟩ := j S sl hs
  refine ⟨tol,pt,dt,?_⟩
  filter_upwards [t,w,plans C,caps,d.wall.separated,deep,bounds,force]
    with Λ acc trial geom rep sep cl bound f
  obtain ⟨p,gp⟩ := geom
  obtain ⟨pl,_,_,_,_,live⟩ := trial
  refine ⟨pl,cl,sep,p,gp,?_⟩
  intro draw
  obtain ⟨o,k⟩ := d.record_family (tol:=tol) (P₀:=P₀) (R:=R) (s:=Sensors.radial _ u S hs)
    pl he pos sep cl (p:=p) (acc p) (fun r => rep r) (fun r => bound r) (fun r => f r) draw
  refine ⟨o,?_⟩
  intro a
  obtain ⟨⟨r,h⟩,onto⟩ := live a
  obtain ⟨z,e,_,rec⟩ := k r
  refine ⟨⟨z,by rw [e]; exact h,rec⟩,?_⟩
  intro u hu
  obtain ⟨r,e'⟩ := onto u hu
  obtain ⟨z,f,_,rec⟩ := k r
  exact ⟨z,f.trans e',rec⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
