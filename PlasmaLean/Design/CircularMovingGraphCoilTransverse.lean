/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphPulseFamily
public import PlasmaLean.Design.CircularMovingGraphPulseSpatial
public import PlasmaLean.Design.CircularMovingGraphFlightWindow
public import PlasmaLean.Design.CircularMovingGraphProtectedCore
public import PlasmaLean.Design.CircularMovingGraphIdealTraceSymbol

/-! # Temperature and signed rates for the realized coil family -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric


open Frequency



open Stress Fields.CylAlgebra

open TraceProduct


/-- The same equilibrium has uniformly independent normalized field
traces on each pressure interface and simultaneous toroidal inventories. -/
theorem coil_equilibrium_transverse (μ p q τ : ℝ) (hp : 0 < μ) (pq : q < p)
    (qh : 0 < q) (pt : 0 < τ) :
    ∃ (l : ℝ) (P : Poly) (u₁ u₂ : InteriorSeed P) (K : Set Space), 0 < l ∧
      IsHarmonic P ∧ Seed.Fits P ∧ IsCompact K ∧
      ∃ c : ℝ, 0 < c ∧ ∃ (N : ℕ) (m : Fin N → Mount), (∀ i, LoopOK K (m i).line) ∧
        ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ amps : Fin N → ℝ,
          let J := totalCurrent m ρ amps
          let C := ⋃ i, (m i).tube ρ
          0 < N ∧ 0 < volume (Function.support J) ∧
          ∃ (j : Jet K 0) (A B D F : AnglePoint → Space) (v : TraceVacuum l j A B D F),
            j = jet K 0 (volumeField μ J) ∧ TraceGap A B c ∧ TraceGap D F c ∧
            TraceGap (v.F ∘ Forms.torusMap v.R v.z) (v.G ∘ Forms.torusMap v.R v.z) (l*c) ∧
            TraceGap (v.G ∘ Forms.torusMap v.S v.w)
              ((volumeField μ J + v.correction.Y) ∘ Forms.torusMap v.S v.w) (l*c) ∧
            let X := v.field (volumeField μ J)
            let U := core v.R v.z
            Stress.Equilibrium Cᶜ μ (v.pressure p q) X ∧
            (∀ φ, |Stress.meridional (Forms.torusMap v.R v.z) v.G φ / μ| ∈ Ioo 0 τ) ∧
            Stress.ZeroPeriod (Forms.torusMap v.S v.w) (volumeField μ J + v.correction.Y) ∧
            CoreStrength U (l⁻¹ • X) ∧
            u₁.ProtectedPair u₂ X U ∧ u₁.PulsePair u₂ X U ∧ u₁.SpatialPair u₂ X U ∧
            VacuumField U X ∧
            (∀ K' : Set Space, IsCompact K' → K' ⊆ U → Flights.Window X K' ∧ Flights.ThermalWindow X K') ∧
            SpatialFamily m ρ μ amps K (v.pressure p q) X := by
  obtain ⟨l,pl,_,i,o,U,V,D,r,extra,P,hx,hh,fit,H,u₁,u₂,r₁,r₂,ch,sh,s₁,s₂,sep,inc,nest,
    strict,out,pr,ri,ps,so,K,I,cp,inside,thin,vac,go⟩ :=
    coil_equilibrium_pulse μ p q τ 0 hp pq qh pt
  let _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp cp
  obtain ⟨c,pc,near⟩ := near_trace_gap i o
  obtain ⟨N,m,ok,coils⟩ := go 0 univ univ_mem _ near ∅ isClosed_empty
    (disjoint_empty _).symm (disjoint_empty _).symm ∅ isCompact_empty (empty_subset _) 0 1 one_pos
  refine ⟨l,P,u₁,u₂,K,pl,hh,fit,cp,c,pc,N,m,ok,?_⟩
  filter_upwards [coils,self_mem_nhdsWithin] with ρ h pos
  obtain ⟨clear,dis,b,x,y,t,z,w,dens,nz,pv,bnd,cp',away,supp,vac',eq,A,B,C,F,e,
    ji,jo,v,inn,outer,mer,zero,moved,sc,vf,acc,d₁,d₂,f₁,f₂,ctr,flow,strong,pair,_,_,bal⟩ := h
  have coreVac := v.vacuum_field_core (volumeField μ (totalCurrent m ρ b)) vf
  obtain ⟨g₁,g₂⟩ := physical_gaps v pl e.1 e.2 vac' away eq
  exact ⟨b,nz.1,pv,_,_,_,_,_,v,eq,e.1,e.2,g₁,g₂,bal,mer,zero,strong,pair.protected_pair coreVac,pair,pair.spatial,coreVac,
    fun _ cp' sub => ⟨Flights.window coreVac cp' sub,Flights.thermal_window (Flights.interior_window coreVac cp' sub)⟩,spatial_family pos ok clear dis nz.2.1 pv bal⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
