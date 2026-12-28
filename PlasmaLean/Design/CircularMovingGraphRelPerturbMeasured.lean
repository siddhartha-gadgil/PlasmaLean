/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPerturbPlan

/-! # Measured gain and transport for localized kinetic perturbations -/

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

theorem collar_pulse (burn : d.RobustBurn) (he : 0 < ε) (survey : d.Survey x y criterion) :
    d.CollarPulse x y ε criterion := by
  obtain ⟨B,b,ba,lo,hi,pc,lh,plans⟩ := survey
  obtain ⟨P,P₀,R,N,Q,k,hc,hq,hp,p₀,hr,hn,pq,u,m⟩ := burn x y (chargeUnit ε)
  obtain ⟨_,bd⟩ := d.cap
  have mh := d.field_continuous.measurable
  obtain ⟨g,h⟩ := matching_geometry d.v.dom.oi d.v.dom.oo d.v.dom.co d.v.nested
    ⟨_,d.wall.pressure.2.1⟩ (fun e => d.v.dom.co.ne_univ (by rw [e,closure_univ]))
  have a := g.pos
  have left := g.inner
  have right := g.outer
  rw [h.total] at a
  rw [h.fraction] at left right
  refine ⟨B,b,ba,lo,hi,pc,lh,P,P₀,R,N,Q,k,hc,hq,hp,p₀,hr,hn,pq,u,?_⟩
  intro α pos
  filter_upwards [m α pos] with L h
  obtain ⟨q,j⟩ := h
  let rate (i : Fin 6) (v : ℝ) := α i / v^3
  have meas (i) : Measurable (rate i) := by unfold rate; fun_prop
  have sg (D : ℝ) := (SheetRun.cube_rates pos (show rate = _ from rfl) D).2.2
  obtain ⟨C,caps⟩ := CompleteRun.operation bd d.wall mh q meas sg P N u he hc hq x y
  have t := accurate_plans (x:=x) (y:=y) d.sharp
    (regular_core d.v.dom.inner d.v.dom.ci) (regular_core d.v.dom.outer d.v.dom.co) b ba
    d.v.dom.nested (by simpa using (lt_div_iff₀ a).mp left) ((div_lt_one a).mp right)
    d.wall.wall.op pc hi C
  refine ⟨q,C,?_⟩
  intro S sl hs
  let s := Sensors.radial _ u S hs
  have s₀ : SheetRun.Settings s P P.A P₀ L c :=
    ⟨hc,hq,pq.trans q.le,le_add_of_nonneg_right (mul_nonneg (by norm_num) hn),le_rfl,rfl,
      fun z hz => Transfer.Window.outer_plateau _ u S z
        ((mem_closedBall_zero_iff.mp hz).trans sl)⟩
  obtain ⟨tol,⟨pt,dt⟩,runs⟩ := j S sl hs
  refine ⟨tol,pt,dt,?_⟩
  filter_upwards [t,plans C,caps,runs,eventually_gt_atTop (0:ℝ)] with Λ acc plansΛ rep live pl
  obtain ⟨p,gp⟩ := plansΛ
  refine ⟨pl,p,gp,acc p,PulsePlan.Accurate.quantified (ha:=d.sharp) (p:=p)
    (acc p) (p.serves_amplitude tol),?_⟩
  intro a
  let K := MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol
  have lift (z : CompleteRun d.v d.H x y (chargeUnit ε) 10 (by norm_num) P P₀ R N Q L s
      rate Λ tol) (hz : z.Modulated a dt) : ∃ r : K, r.run = z := by
    obtain ⟨cells,tr,w⟩ := rep z
    have clear := z.modulated_local hz d.wall d.field_continuous (sg L) pl u s₀ k tr
    obtain ⟨σ,cert,valid⟩ := w _ _ d.W 13 clear
    exact ⟨⟨z,cells,tr,clear,σ,cert,valid⟩,rfl⟩
  obtain ⟨z,hz⟩ := live ⟨pt.le,le_rfl⟩ a dt
  obtain ⟨r,e⟩ := lift z hz
  exact ⟨⟨r,by rw [e]; exact hz⟩,lift⟩

end Device

/-- The unmodified ten-second experiment, survival for general small
angular launch changes, and the measured family on the same marked tori. -/
theorem ten_second_collar (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ d : Device τ b, d.TenSeconds ∧ d.RobustBurn ∧
      ∀ {c : ℝ} (x : Zone d.a c 1) (y : Zone d.a c 0.9) (ε : ℝ), 0 < ε →
        d.CollarPulse x y ε d.markedCuts := by
  obtain ⟨d,nominal,burn⟩ := ten_second_robust τ b pt pb
  exact ⟨d,nominal,burn,fun {_} x y _ he => d.collar_pulse burn he (d.anchored_plans x y)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
