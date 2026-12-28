/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakCoils
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakUniversal

/-! # Arbitrarily strong physical devices with one fixed sheet-current bound -/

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

open Stability.Peak


theorem jump_of_price {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C U₀ : ℝ} (wall : WallData v H μ p₁ p₂ β i o U V D W Ψ C)
    (price : SmallSheet U₀ v H) : Jump v H i o Ψ (max 0 U₀) := by
  obtain ⟨_,vac,sub,ej⟩ := wall.pressure.2.2.1
  have ev (x : ↥K) : jetValue j x = H x := by rw [ej,jetValue_vacuum vac sub]
  constructor
  · intro q
    rw [wall.first,v.trace₁,v.trace₂]
    exact (price.1 _).trans (le_max_right ..)
  intro q
  have eq := v.trace₄ q
  rw [ev] at eq
  rw [wall.last,v.trace₃,Pi.add_apply,eq]
  exact (price.2 _).trans (le_max_right ..)

/-- One preparation and fixed positive geometric constants work at
arbitrarily large reference amplitude. The winding, wall, and physical
scale thresholds can depend on the chosen amplitude. -/
theorem priced_devices (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Preparation) (K : ℝ≥0) (r U₀ : ℝ), 0 < r ∧ 0 ≤ U₀ ∧
      ∀ M : ℝ, ∃ d : Device τ b, d.a = a ∧ CompleteWall d.a pulsePermeability b d.v d.H ∧
        PolarShape K r d.v d.H ∧ Jump d.v d.H d.i d.o d.Ψ U₀ ∧ M < d.l := by
  obtain ⟨a,ha⟩ := sharp_exists
  have zones : ∀ c ∈ Icc (52000:ℝ) 52002, ∃ x : Zone a c 1, ∃ y : Zone a c 0.9,
      Homogeneous x ∧ Homogeneous y := by
    intro c hc
    obtain ⟨x⟩ := a.zone hc (show (1:ℝ) ∈ Icc 0.9 1 by constructor <;> norm_num)
    obtain ⟨y⟩ := a.zone hc (show (0.9:ℝ) ∈ Icc 0.9 1 by constructor <;> norm_num)
    exact ⟨x,y,⟨x.performance,x.vlasov⟩,y.performance,y.vlasov⟩
  obtain ⟨C,hc,hd⟩ := variational_wall_choice pulsePermeability_pos
    (p := 512696.52288) (q := 461426.870592) (by norm_num) (by norm_num) pb
  obtain ⟨K₀,r,U₀,pr,run⟩ := priced_coils pulsePermeability_pos
    (p := 512696.52288) (q := 461426.870592) (by norm_num) (by norm_num) pt hc hd
  refine ⟨a,K₀,r,max 0 U₀,pr,le_max_left ..,?_⟩
  intro M
  have base := (run M).with_cap.finite_energy.incident
  obtain ⟨l,P,u₁,u₂,K,_,_,_,cp,_,_,_,_,_,_,n,m,loops,sizes⟩ := base
  obtain ⟨ρ,amps,h⟩ := sizes.exists
  dsimp only at h
  obtain ⟨pr,_,_,j,A,B,D,F,v,_,_,_,_,_,_,_,_,_,inner,outer,_,_,pair,_,vac,_,fam,⟨⟨⟨⟨⟨op,small⟩,shape,large⟩,bd⟩,mem⟩,cH,dH⟩⟩ := h
  obtain ⟨R,z,S,w,f,g,k,h₁,h₂,sub,land,st,ins,curr,e₀,e₁,e₂,pe,e,fst,u,co,co',_⟩ := pair
  let mk : Marked u₁ u₂ _ _ := ⟨R,z,S,w,f,g,k,h₁,h₂,sub,land,st,ins,curr⟩
  have full := complete_of_data ha op mem cH dH bd
  have can := QuantifiedWall.canonical ha (OperatingWall.quantified ha (operating_wall full))
  obtain ⟨core,i,o,U,V,T,W,Ψ,C,wall,β,_,var,tr⟩ := can
  exact ⟨⟨a,ha,zones,K,cp,n,m,ρ,amps,pr,loops,_,rfl,core.2.2.1,l,j,A,B,D,F,v,
    core.2.2.2.2.1,fam,inner,outer,P,u₁,u₂,mk,co.connected.nonempty,
    ⟨e₀,e₁,e₂,pe,e,fst,u,co,co'⟩,vac,i,o,U,V,T,W,Ψ,C,wall,β,var,tr⟩,rfl,core,shape,jump_of_price wall small,large⟩

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
