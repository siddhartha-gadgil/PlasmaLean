/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCoilFrames
public import PlasmaLean.Design.CircularMovingGraphLoadPair

/-! # High-frequency load estimates for the realized coil family -/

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


/-- A finite exceptional Fourier band for each continuous pair of surface
potentials on the actual pressure interfaces. The four weak flux identities
for the first variations are hypotheses of the estimate. -/
theorem coil_equilibrium_high (μ p q τ : ℝ) (hp : 0 < μ) (pq : q < p)
    (qh : 0 < q) (pt : 0 < τ) :
    ∃ (l : ℝ) (P : Poly) (u₁ u₂ : InteriorSeed P) (K : Set Space), 0 < l ∧
      IsHarmonic P ∧ Seed.Fits P ∧ IsCompact K ∧
      ∃ i o : CurvedFace, (∃ U V D, ReferenceStack i o l μ p q U V D) ∧
      Disjoint (range i.toTestFace.map) (range o.toTestFace.map) ∧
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
            FluxFrame (Forms.torusMap v.R v.z)
              (v.F ∘ Forms.torusMap v.R v.z) (v.G ∘ Forms.torusMap v.R v.z) ∧
            FluxFrame (Forms.torusMap v.S v.w) (v.G ∘ Forms.torusMap v.S v.w)
              ((volumeField μ J + v.correction.Y) ∘ Forms.torusMap v.S v.w) ∧
            Load.High (Forms.torusMap v.R v.z) (Forms.torusMap v.S v.w)
              (v.F ∘ Forms.torusMap v.R v.z) (v.G ∘ Forms.torusMap v.R v.z)
              (v.G ∘ Forms.torusMap v.S v.w)
              ((volumeField μ J + v.correction.Y) ∘ Forms.torusMap v.S v.w) ∧
            (∃ Ψ : Space ≃ₜ Space, RegularMove Ψ ∧
              (∃ R : ℝ, EqOn Ψ id (Metric.ball (0 : Space) R)ᶜ) ∧ Ψ (circle 0) = circle 0 ∧
              (∀ u, Ψ (i.toTestFace.map u) = Forms.torusMap v.R v.z u) ∧
              (∀ u, Ψ (o.toTestFace.map u) = Forms.torusMap v.S v.w u) ∧
              Ψ '' core i.R i.z = core v.R v.z ∧ Ψ '' core o.R o.z = core v.S v.w) ∧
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
  obtain ⟨l,P,u₁,u₂,K,pl,hh,fit,cp,i,o,ref,off,c,pc,N,m,ok,go⟩ :=
    coil_equilibrium_frames μ p q τ hp pq qh pt
  refine ⟨l,P,u₁,u₂,K,pl,hh,fit,cp,i,o,ref,off,c,pc,N,m,ok,?_⟩
  filter_upwards [go] with ρ data
  obtain ⟨b,nz,pv,j,A,B,D,F,v,eq,g₁,g₂,g₃,g₄,fr₁,fr₂,moved,rest⟩ := data
  refine ⟨b,nz,pv,j,A,B,D,F,v,eq,g₁,g₂,g₃,g₄,fr₁,fr₂,?_,moved,rest⟩
  obtain ⟨Ψ,reg,⟨R,fix⟩,_,mi,mo,_⟩ := moved
  exact Load.pair_high reg fix off mi mo
    (v.dom.inner.contDiff_torusMap.of_le (by norm_num))
    (v.dom.outer.contDiff_torusMap.of_le (by norm_num)) fr₁ fr₂

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
