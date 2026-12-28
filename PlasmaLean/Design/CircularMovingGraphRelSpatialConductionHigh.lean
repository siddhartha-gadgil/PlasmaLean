/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionLift
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDevice
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPressure

/-! # Physical reference devices at arbitrary amplitude -/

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

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic

open Rel.Kernel
open scoped NNReal

variable {τ b : ℝ}

theorem complete_of_data (ha : a.Sharp)
    (op : VariationalWall pulsePermeability 512696.52288 461426.870592 b v H)
    (m : MemLp H 2 volume) (cH : Continuous H) (dH : Tendsto H (cocompact Space) (𝓝 0))
    (bd : ∃ C, LaunchCap.Bounds v H C) : CompleteWall a pulsePermeability b v H := by
  obtain ⟨i,o,U,V,D,W,Ψ,C,d,β,dyn,path⟩ := op
  have ctl : ControlledWall a pulsePermeability b v H := by
    refine ⟨⟨i,o,U,V,D,W,Ψ,C,d,β,dyn,path,?_⟩,?_⟩
    · intro c x y
      exact ⟨AtPressure.reacting x y v H d.pressure,fun R hR =>
        Cuts.SI.test ((Cuts.wall_tested d hR).pair ha x y) d.wall.op⟩
    intro c x y e
    exact (unif_burn v d m x y e 1 one_pos).controlled 10 (by norm_num)
  refine ⟨ctl,m,cH,dH,bd,?_⟩
  obtain ⟨C₀,b₀⟩ := bd
  exact fun {_} x y e => (ctl.2 x y e).complete (by norm_num) le_rfl d b₀ m cH dH

/-- One preparation and fixed positive geometric constants work at
arbitrarily large reference amplitude. The winding, wall, and physical
scale thresholds can depend on the chosen amplitude. -/
theorem high_devices (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Preparation) (K : ℝ≥0) (r : ℝ), 0 < r ∧
      ∀ M : ℝ, ∃ d : Device τ b, d.a = a ∧ CompleteWall d.a pulsePermeability b d.v d.H ∧
        Shape K r d.v d.H ∧ M < d.l := by
  obtain ⟨a,ha⟩ := sharp_exists
  have zones : ∀ c ∈ Icc (52000:ℝ) 52002, ∃ x : Zone a c 1, ∃ y : Zone a c 0.9,
      Homogeneous x ∧ Homogeneous y := by
    intro c hc
    obtain ⟨x⟩ := a.zone hc (show (1:ℝ) ∈ Icc 0.9 1 by constructor <;> norm_num)
    obtain ⟨y⟩ := a.zone hc (show (0.9:ℝ) ∈ Icc 0.9 1 by constructor <;> norm_num)
    exact ⟨x,y,⟨x.performance,x.vlasov⟩,y.performance,y.vlasov⟩
  obtain ⟨C,hc,hd⟩ := variational_wall_choice pulsePermeability_pos
    (p := 512696.52288) (q := 461426.870592) (by norm_num) (by norm_num) pb
  obtain ⟨K₀,r,pr,run⟩ := covered_coils pulsePermeability_pos
    (p := 512696.52288) (q := 461426.870592) (by norm_num) (by norm_num) pt hc hd
  refine ⟨a,K₀,r,pr,?_⟩
  intro M
  have base := (run M).with_cap.finite_energy.incident
  obtain ⟨l,P,u₁,u₂,K,_,_,_,cp,_,_,_,_,_,_,n,m,loops,sizes⟩ := base
  obtain ⟨ρ,amps,h⟩ := sizes.exists
  dsimp only at h
  obtain ⟨pr,_,_,j,A,B,D,F,v,_,_,_,_,_,_,_,_,_,inner,outer,_,_,pair,_,vac,_,fam,⟨⟨⟨⟨op,shape,large⟩,bd⟩,mem⟩,cH,dH⟩⟩ := h
  obtain ⟨R,z,S,w,f,g,k,h₁,h₂,sub,land,st,ins,curr,e₀,e₁,e₂,pe,e,fst,u,co,co',_⟩ := pair
  let mk : Marked u₁ u₂ _ _ := ⟨R,z,S,w,f,g,k,h₁,h₂,sub,land,st,ins,curr⟩
  have full := complete_of_data ha op mem cH dH bd
  have can := QuantifiedWall.canonical ha (OperatingWall.quantified ha (operating_wall full))
  obtain ⟨core,i,o,U,V,T,W,Ψ,C,wall,β,_,var,tr⟩ := can
  exact ⟨⟨a,ha,zones,K,cp,n,m,ρ,amps,pr,loops,_,rfl,core.2.2.1,l,j,A,B,D,F,v,
    core.2.2.2.2.1,fam,inner,outer,P,u₁,u₂,mk,co.connected.nonempty,
    ⟨e₀,e₁,e₂,pe,e,fst,u,co,co'⟩,vac,i,o,U,V,T,W,Ψ,C,wall,β,var,tr⟩,rfl,core,shape,large⟩

theorem radial_eq (R z : ℝ → ℝ → ℝ) (u : AnglePoint) :
    √(Design.RationalStellarator.r2 (torusMap R z u)) = |R u.1 u.2| := by
  rw [← Real.sqrt_sq_eq_abs]
  congr 1
  change (R u.1 u.2 * cos u.2)^2 + (R u.1 u.2 * sin u.2)^2 = _
  linear_combination (R u.1 u.2)^2 * cos_sq_add_sin_sq u.2

theorem linked_amplitude {K : ℝ≥0} {r : ℝ} (d : Device τ b) (pr : 0 < r)
    (sh : Shape K r d.v d.H) :
    (2*π*r*r / pulsePermeability) * d.l ≤ |linked d.v d.H pulsePermeability| := by
  apply amplitude_lower d.wall.pressure d.outer pulsePermeability_pos (by norm_num)
    pr.le pr.le _ sh.2.2.2.2
  intro u
  rw [← radial_eq d.v.S d.v.w]
  exact (sh.2.2.2.1 _ (mem_range_self u)).le

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
