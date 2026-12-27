/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphGasLaunchMesh

/-! # A neutral three-species angular mesh for the corrected finite winding tubes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set MeasureTheory Fields Filter Topology Bath
open PlasmaLean.Circular.Construction.Flow
open Harmonic Axis Control Forms Contract CircleEquation
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open PhaseData CoilControl CoilControl.SmoothBoundary
open scoped ContDiff

open scoped RealInnerProductSpace

def dtShare (i : Fin 3) : ℝ := if i = 2 then 1/2 else 1/4

def dtCharge (Z : ℝ) (i : Fin 3) : ℝ := if i = 2 then -Z else Z

theorem dt_neutral (Z : ℝ) : (∀ i, 0 ≤ dtShare i) ∧
    (∑ i, dtShare i) = 1 ∧ (∑ i, dtCharge Z i * dtShare i) = 0 := by
  refine ⟨fun i => ?_,?_,?_⟩
  · unfold dtShare
    split <;> norm_num
  · norm_num [Fin.sum_univ_three,dtShare]
  · norm_num [Fin.sum_univ_three,dtShare,dtCharge]
    ring

namespace GraphMetric

/-- A single pressure-matched neutral launch works for every angular law,
magnetic smoothing index and time step. No reaction or mesh limit is asserted. -/
theorem coil_dt_mesh (μ p q τ : ℝ) (hp : 0 < μ) (pq : q < p)
    (qh : 0 < q) (pt : 0 < τ) :
    ∃ (l : ℝ) (K : Set Space), 0 < l ∧ IsCompact K ∧
      ∃ (N : ℕ) (m : Fin N → Mount), (∀ i, LoopOK K (m i).line) ∧
        ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ amps : Fin N → ℝ,
          let J := totalCurrent m ρ amps
          let C := ⋃ i, (m i).tube ρ
          0 < N ∧ 0 < volume (Function.support J) ∧
          ∃ (j : Jet K 0) (A B D F : AnglePoint → Space) (v : TraceVacuum l j A B D F),
            j = jet K 0 (volumeField μ J) ∧
            Stress.Equilibrium Cᶜ μ (v.pressure p q) (v.field (volumeField μ J)) ∧
            VacuumField (core v.R v.z) (v.field (volumeField μ J)) ∧
            (∃ G, EqOn G (v.field (volumeField μ J)) (core v.R v.z) ∧
              MeshDomain G (core v.R v.z) (torusMap v.R v.z)) ∧
            ∃ (M : ℝ) (Y : ℕ → Space → Space), 0 < M ∧
              (∀ k, MeshDomain (Y k) (core v.S v.w) (torusMap v.S v.w)) ∧
              (∀ k x, ‖Y k x‖ ≤ M) ∧
              Tendsto (fun k => ∫ x in core v.S v.w,
                ‖Y k x - v.field (volumeField μ J) x‖) atTop (𝓝 0) ∧
              ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
                [FiniteDimensional ℝ V] (ψ : Space → V), ContDiff ℝ 2 ψ →
                HasCompactSupport ψ → (∀ y ∈ frontier (core v.S v.w), ψ y = 0) →
              ∀ (T Z : ℝ) (m₀ b₀ : Fin 3 → ℝ), 0 < T → (∀ i, 0 < m₀ i) →
                (∀ i, 0 < b₀ i) →
                ∃ f : GasState (core v.S v.w) T b₀ m₀,
                  (∀ i, f.val i = cellGas T (m₀ i)
                    (partialNumber T (core v.S v.w) (v.pressure p q) dtShare i)) ∧
                  totalMoment ψ (core v.S v.w) (dtCharge Z) f.val = 0 ∧
                  (∀ x ∈ core v.S v.w, ∀ a d : Space,
                    (∑ i, ∫ w, m₀ i * ⟪a,w⟫ * ⟪d,w⟫ * f.val i (x,w)) =
                      v.pressure p q x * ⟪a,d⟫) ∧
                  ∀ k h, 0 ≤ h → ∀ ν : Fin 3 → ℝ → ℝ, (∀ i, Measurable (ν i)) →
                    PitchHistory (Y k) ψ (torusMap v.S v.w) (dtCharge Z) h ν f := by
  obtain ⟨l,K,pl,cp,N,m,ok,go⟩ := coil_equilibrium_mesh μ p q τ hp pq qh pt
  refine ⟨l,K,pl,cp,N,m,ok,?_⟩
  filter_upwards [go] with ρ h
  obtain ⟨amps,nz,pv,j,A,B,D,F,v,e,bal,vac,inner,M,Y,pm,dom,bd,lim⟩ := h
  refine ⟨amps,nz,pv,j,A,B,D,F,v,e,bal,vac,inner,M,Y,pm,dom,bd,lim,?_⟩
  intro V _ _ _ ψ s k van T Z m₀ b₀ tp mp bp
  obtain ⟨r,t,c⟩ := dt_neutral Z
  obtain ⟨f,eq,ch,te,u⟩ := v.pressure_mesh pq qh tp mp bp (dtCharge Z) r t c s k van
  exact ⟨f,eq,ch,te,fun i => u _ (dom i)⟩

end GraphMetric
end PlasmaLean.Circular.Construction.Flow.Persist
