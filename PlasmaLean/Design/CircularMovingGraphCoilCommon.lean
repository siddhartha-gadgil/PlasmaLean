/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphPulseControl
public import PlasmaLean.Design.CircularMovingGraphLinearWindowThermal

/-! # A common linear pulse interval for the realized coil family -/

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


variable {K : Set Space} {n : ℕ} {j : Jet K n} {A B D E : Map3} {l : ℝ}


/-- The scaled weak wave and prescribed-field particle bounds apply on
the same time interval for the same equilibrium. No feedback between
the two models is assumed or proved. -/
theorem coil_equilibrium_common (μ p q τ : ℝ) (hp : 0 < μ) (pq : q < p)
    (qh : 0 < q) (pt : 0 < τ) :
    ∃ (l : ℝ) (P : Poly) (u₁ u₂ : InteriorSeed P) (K : Set Space), 0 < l ∧
      IsHarmonic P ∧ Seed.Fits P ∧ IsCompact K ∧
      ∃ (N : ℕ) (m : Fin N → Mount), (∀ i, LoopOK K (m i).line) ∧
        ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ amps : Fin N → ℝ,
          let J := totalCurrent m ρ amps
          let C := ⋃ i, (m i).tube ρ
          0 < N ∧ 0 < volume (Function.support J) ∧
          ∃ (j : Jet K 0) (A B D F : AnglePoint → Space) (v : TraceVacuum l j A B D F),
            j = jet K 0 (volumeField μ J) ∧
            (∃ (Ψ : Space ≃ₜ Space) (i o : CurvedFace), RegularMove Ψ ∧
              (∀ u, Ψ (i.toTestFace.map u) = Forms.torusMap v.R v.z u) ∧
              (∀ u, Ψ (o.toTestFace.map u) = Forms.torusMap v.S v.w u) ∧
              ∃ hc : ContinuousOn (volumeField μ J) K,
                PulseControl v (volumeField μ J) (movedNormal Ψ i) (movedNormal Ψ o) μ p q hc) ∧
            let X := v.field (volumeField μ J)
            let U := core v.R v.z
            Stress.Equilibrium Cᶜ μ (v.pressure p q) X ∧
            (∀ φ, |Stress.meridional (Forms.torusMap v.R v.z) v.G φ / μ| ∈ Ioo 0 τ) ∧
            Stress.ZeroPeriod (Forms.torusMap v.S v.w) (volumeField μ J + v.correction.Y) ∧
            u₁.LinearThermalPair u₂ X U ∧ SpatialFamily m ρ μ amps K (v.pressure p q) X := by
  obtain ⟨l,P,u₁,u₂,K,pl,hh,fit,cp,i,o,_,_,_,_,N,m,ok,go⟩ :=
    coil_equilibrium_weak μ p q τ hp pq qh pt
  refine ⟨l,P,u₁,u₂,K,pl,hh,fit,cp,N,m,ok,?_⟩
  filter_upwards [go] with ρ h
  obtain ⟨b,nz,pv,j,A,B,D,F,v,e,_,_,_,_,_,_,
    ⟨Ψ,reg,_,_,mi,mo,_,_,_,_,_,hc,_,weak,_,_⟩,
    bal,mer,zero,_,_,_,sp,vac,_,family⟩ := h
  exact ⟨b,nz,pv,j,A,B,D,F,v,e,⟨Ψ,i,o,reg,mi,mo,hc,
    WeakEvolution.pulse v _ _ _ μ p q hc weak⟩,bal,mer,zero,sp.linear.thermal vac v.dom.ci,family⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
