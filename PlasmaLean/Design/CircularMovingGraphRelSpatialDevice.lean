/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialCoreBalance
public import PlasmaLean.Design.CircularMovingGraphRelSpatialBeta
public import PlasmaLean.Design.CircularMovingGraphRelSpatialPeriod
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDynamic
public import PlasmaLean.Design.CircularMovingGraphRelSpatialBudget
public import PlasmaLean.Design.CircularMovingGraphRelSpatialWallExample
public import PlasmaLean.Design.CircularMovingGraphRelHeatUniform
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAfterReleaseForce

/-! # Common witnesses for the winding, positive-pressure equilibrium and kinetic experiments -/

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

/-- Reference data chosen before the reaction coefficient, scattering law,
sensors or physical size. The current bound τ is in reference units. -/
structure Device (τ b : ℝ) where
  a : Preparation
  sharp : a.Sharp
  zones : ∀ c ∈ Icc (52000:ℝ) 52002, ∃ x : Zone a c 1, ∃ y : Zone a c 0.9,
    Homogeneous x ∧ Homogeneous y
  K : Set Space
  compact : IsCompact K
  n : ℕ
  mount : Fin n → Mount
  ρ : ℝ
  amps : Fin n → ℝ
  radius : 0 < ρ
  loops : ∀ i, LoopOK K (mount i).line
  H : Space → Space
  winding : H = volumeField pulsePermeability (totalCurrent mount ρ amps)
  field_continuous : Continuous H
  l : ℝ
  j : Jet K 0
  A : AnglePoint → Space
  B : AnglePoint → Space
  D : AnglePoint → Space
  F : AnglePoint → Space
  v : TraceVacuum l j A B D F
  cap : ∃ C, LaunchCap.Bounds v H C
  family : SpatialFamily mount ρ pulsePermeability amps K
    (v.pressure 512696.52288 461426.870592) (v.field H)
  inner : ∀ φ, |meridional (torusMap v.R v.z) v.G φ / pulsePermeability| ∈ Ioo 0 τ
  outer : ZeroPeriod (torusMap v.S v.w) (H + v.correction.Y)
  poly : Poly
  u₁ : InteriorSeed poly
  u₂ : InteriorSeed poly
  pair : Marked u₁ u₂ (v.field H) (core v.R v.z)
  inhabited : (core pair.R pair.z).Nonempty
  confinement : ∃ e₀ e₁ e₂ : ℝ, 0 < e₀ ∧ e₀ < e₁ ∧ e₁ < e₂ ∧ e₂ < 1 ∧
    ConfiningCore (v.field H) pair.R pair.z e₀ e₁ ∧
    ConfiningCore (v.field H) pair.S pair.w e₁ e₂
  vac : VacuumField (core v.R v.z) (v.field H)
  i : CurvedFace
  o : CurvedFace
  U : Set Space
  V : Set Space
  shell : Set Space
  W : Set Space
  Ψ : Space ≃ₜ Space
  C : ℝ
  wall : WallData v H pulsePermeability 512696.52288 461426.870592 b i o U V shell W Ψ C
  beta : PlasmaBeta pulsePermeability 512696.52288 461426.870592 v H
  variation : ∀ f g X Y, PlasmaMotion i o Ψ f g X Y → ContDiff ℝ 2 X → ContDiff ℝ 2 Y →
    ∃ T Φ, WallPath.PhysicalVariation v H i o W Ψ pulsePermeability
      512696.52288 461426.870592 f g X Y T Φ
  trials : ∀ {c : ℝ} (x : Zone a c 1) (y : Zone a c 0.9),
    Reacting x y pulsePermeability v H ∧
    (∀ R, 0 ≤ R → SI.KineticTest x y (core v.R v.z) (core v.S v.w) W R) ∧
    ∀ ε : ℝ, 0 < ε → LaunchJumps x y ε v H ∧ CanonicalPulse v H x y ε W

/-- One actual positive-thickness winding and fixed conducting wall, with no
remaining existence hypothesis on the magnetic data or the kinetic inputs. -/
theorem device_with_transport (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ d : Device τ b, CompleteWall d.a pulsePermeability b d.v d.H := by
  obtain ⟨a,ha,zones,base⟩ := coil_canonical τ b pt pb
  obtain ⟨l,P,u₁,u₂,K,_,_,_,cp,_,_,_,_,_,_,n,m,loops,sizes⟩ := base
  obtain ⟨ρ,amps,h⟩ := sizes.exists
  dsimp only at h
  obtain ⟨pr,_,_,j,A,B,D,F,v,_,_,_,_,_,_,_,_,_,inner,outer,_,_,pair,_,vac,_,fam,op⟩ := h
  obtain ⟨R,z,S,w,f,g,k,h₁,h₂,sub,land,st,ins,curr,e₀,e₁,e₂,pe,e,fst,u,co,co',_⟩ := pair
  let mk : Marked u₁ u₂ _ _ := ⟨R,z,S,w,f,g,k,h₁,h₂,sub,land,st,ins,curr⟩
  obtain ⟨core,i,o,U,V,T,W,Ψ,C,wall,β,_,var,tr⟩ := op
  exact ⟨⟨a,ha,zones,K,cp,n,m,ρ,amps,pr,loops,_,rfl,core.2.2.1,l,j,A,B,D,F,v,
    core.2.2.2.2.1,fam,inner,outer,P,u₁,u₂,mk,co.connected.nonempty,
    ⟨e₀,e₁,e₂,pe,e,fst,u,co,co'⟩,vac,i,o,U,V,T,W,Ψ,C,wall,β,var,tr⟩,core⟩

theorem device_exists (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    Nonempty (Device τ b) := by
  obtain ⟨d,_⟩ := device_with_transport τ b pt pb
  exact ⟨d⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
