/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnCoilJumps
/-! # A homogeneous reference pulse on the actual finite-winding equilibrium volumes -/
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

open Burn.Operating

/-- The same positive-thickness windings support the two SI pressure values
of a calibrated homogeneous comparison. The volumes are measured on this
equilibrium. Performance requires the separately supplied plant limits.
This theorem makes no spatial transport assertion for the burn histories. -/
theorem coil_homogeneous_performance (μ τ : ℝ) (hp : 0 < μ) (pt : 0 < τ) :
    ∃ a b : Layer, Nominal 0.01 a ∧ Nominal 0.009 b ∧
      (∀ i, a.temp i 0 = 15 ∧ b.temp i 0 = 15) ∧
      ∃ (l : ℝ) (K : Set Space), 0 < l ∧ IsCompact K ∧
        ∃ (N : ℕ) (m : Fin N → Mount), (∀ i, LoopOK K (m i).line) ∧
          ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ amps : Fin N → ℝ,
            let J := totalCurrent m ρ amps
            let C := ⋃ i, (m i).tube ρ
            0 < ρ ∧ 0 < N ∧ 0 < volume (Function.support J) ∧
            ∃ (j : Jet K 0) (A B D F : AnglePoint → Space) (v : TraceVacuum l j A B D F),
              j = jet K 0 (volumeField μ J) ∧
              let X := v.field (volumeField μ J)
              let P := v.pressure 480652.9902 432587.69118
              Stress.Equilibrium Cᶜ μ P X ∧ SpatialFamily m ρ μ amps K P X ∧
              (∀ φ, |Stress.meridional (Forms.torusMap v.R v.z) v.G φ / μ| ∈ Ioo 0 τ) ∧
              Stress.ZeroPeriod (Forms.torusMap v.S v.w) (volumeField μ J + v.correction.Y) ∧
              v.ChargedJumps (volumeField μ J) μ a b ∧
              (∀ t ∈ Burn.Operating.I, v.pressure (a.pascal (10^20) t) (b.pascal (9*10^19) t) = P) ∧
              ∃ g : Geometry, g.Matches (core v.R v.z) (core v.S v.w) ∧
                (∫ x, P x) = 30 * Fusion.keV * g.count 1 ∧
                ∀ p : Plant, p.Safe → FinitePulsePerformance (spec g) (history g p a b) := by
  obtain ⟨a,b,ha,hb,perf⟩ := homogeneous_performance
  obtain ⟨l,pl,_,i,o,U,V,D,r,extra,P,hx,hh,fit,H,u₁,u₂,r₁,r₂,ch,sh,s₁,s₂,sep,inc,nest,
    strict,out,pr,ri,ps,so,K,I,cp,inside,thin,vac,go⟩ :=
    coil_equilibrium_pulse μ 480652.9902 432587.69118 τ 0 hp (by norm_num) (by norm_num) pt
  let _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp cp
  have near : NearTraces i o univ := fun _ _ _ _ _ _ _ _ => univ_mem
  obtain ⟨N,m,ok,coils⟩ := go 0 univ univ_mem _ near ∅ isClosed_empty
    (by simp) (by simp) ∅ isCompact_empty (empty_subset _) 0 1 one_pos
  refine ⟨a,b,ha,hb,fun i => ⟨ha.launch i,hb.launch i⟩,l,K,pl,cp,N,m,ok,?_⟩
  filter_upwards [coils,self_mem_nhdsWithin] with ρ h pos
  obtain ⟨clear,dis,amps,x,y,t,z,w,dens,nz,pv,bnd,cp',away,supp,vac',eq,A,B,C,F,e,
    ji,jo,v,inn,outer,mer,zero,moved,sc,vf,acc,d₁,d₂,f₁,f₂,ctr,flow,strong,pair,_,_,bal⟩ := h
  have proper : core v.S v.w ≠ univ := by
    intro he
    have mem : Forms.torusMap v.S v.w 0 ∈ core v.S v.w := he.symm ▸ mem_univ _
    exact pathComponentIn_subset mem (mem_range_self _)
  obtain ⟨g,hg⟩ := matching_geometry v.dom.oi v.dom.oo v.dom.co v.nested ⟨_,ctr⟩ proper
  exact ⟨amps,pos,nz.1,pv,_,_,_,_,_,v,eq,bal,spatial_family pos ok clear dis nz.2.1 pv bal,
    mer,zero,v.charged_jumps pl vac' away eq ji jo a b,fun t _ => v.burn_pressure a b t,
    g,hg,v.pressure_integral hg,perf g⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
