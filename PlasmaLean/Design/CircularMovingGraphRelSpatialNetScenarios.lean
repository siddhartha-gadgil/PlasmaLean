/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialNetRecord

/-! # A common scale for all prescribed net transport and operating tolerances -/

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
open scoped ContDiff ENNReal

namespace Device

variable {τ b c ε : ℝ} (d : Device τ b)
variable {x : Zone d.a c 1} {y : Zone d.a c 0.9}

theorem net_ready_for (op : d.RobustOperation x y ε d.markedCuts)
    {α : Fin 6 → ℝ} (ha : ∀ i, 0 ≤ α i)
    {e m z f : ℝ} (pe : 0 < e) (pm : 0 < m) (pz : 0 < z) (pf : 0 < f)
    {frac joules : ℝ} (pn : 0 < frac) (pj : 0 < joules) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ Λ : ℝ in atTop,
      d.NetReadyFor x y ε α e m z f frac joules δ Λ := by
  obtain ⟨B,reg,ba,lo,hi,_,_,P,P₀,R,N,Q,_,hc,hq,_,_,_,_,_,u,w⟩ := op
  obtain ⟨L,ql,C,E₀,B₀,Z,F,_,_,_,_,test⟩ := (w α ha).exists
  let S := max L (Rel.Collision.A+7000)
  have sf : Rel.Collision.A+7000 ≤ S := le_max_right _ _
  obtain ⟨tol,pt,dt,trial⟩ := test S (le_max_left _ _) sf
  have scales : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  have small (a : ℝ) {δ : ℝ} (p : 0 < δ) :
      ∀ᶠ Λ : ℝ in atTop, a / (SI.light*Λ) < δ :=
    ((tendsto_const_nhds (x:=a)).div_atTop scales).eventually (gt_mem_nhds p)
  have net := d.net_small reg ba ql ha P N ε C (half_pos pn) pj
  filter_upwards [Ioc_mem_nhdsGT pt] with δ hδ
  filter_upwards [small E₀ pe,small B₀ pm,small Z pz,small F pf,trial,net] with Λ a b g h r j
  refine ⟨P,P₀,R,N,Q,L,C,Sensors.radial _ u S sf,B,lo,hi,E₀,B₀,Z,F,tol,
    hc,hq,ql,hδ.1,hδ.2,a,b,g,h,dt,r,?_⟩
  intro p z'
  exact ⟨j p z',fun _ _ rec => rec.net_report pn.le (j p z')⟩

/-- Over any finite choice of settings, the same perturbation radius
and physical scale also meet both net transport tolerances on every
observed cut. The particle tolerance is dimensionless. The laboratory
energy tolerance is joules per electron initially within that cut. -/
def NetScenarios : Prop :=
  let I := Icc (52000:ℝ) 52002
  ∃ x : ∀ c : I, Zone d.a c.val 1, ∃ y : ∀ c : I, Zone d.a c.val 0.9,
    (∀ c, Homogeneous (x c) ∧ Homogeneous (y c) ∧
      Reacting (x c) (y c) pulsePermeability d.v d.H) ∧
    ∀ ε : ℝ, 0 < ε →
    (∀ c, LaunchJumps (x c) (y c) ε d.v d.H ∧
      d.RobustOperation (x c) (y c) ε d.markedCuts) ∧
    ∀ (ι : Type) [Finite ι] (w : ι → I) (α : ι → Fin 6 → ℝ), (∀ i j, 0 ≤ α i j) →
      ∀ e m z f frac joules : ℝ, 0 < e → 0 < m → 0 < z → 0 < f → 0 < frac → 0 < joules →
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ Λ : ℝ in atTop,
        ∀ i, d.NetReadyFor (x (w i)) (y (w i)) ε (α i) e m z f frac joules δ Λ

theorem Scenarios.with_transport (h : d.Scenarios) : d.NetScenarios := by
  obtain ⟨x,y,k,w⟩ := h
  refine ⟨x,y,k,?_⟩
  intro ε he
  have u := (w ε he).1
  refine ⟨u,?_⟩
  intro ι _ a α pos e m z f frac joules pe pm pz pf pn pj
  have h (i : ι) := d.net_ready_for (u (a i)).2 (pos i) pe pm pz pf pn pj
  filter_upwards [eventually_all.mpr h] with δ hδ
  exact eventually_all.mpr hδ

end Device

theorem ten_second_net_transport (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ d : Device τ b, d.TenSeconds ∧ d.RobustBurn ∧ d.Scenarios ∧ d.NetScenarios := by
  obtain ⟨d,h,g,s⟩ := ten_second_scenarios τ b pt pb
  exact ⟨d,h,g,s,s.with_transport d⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
