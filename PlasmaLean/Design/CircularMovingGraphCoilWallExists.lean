/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCoilWall
public import PlasmaLean.Design.CircularMovingGraphCoilWeak

/-! # Absorbing vessels on the corrected finite-coil equilibrium -/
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
open Bath
/-- Wall data for the actual corrected surface, with the outward normal
and area evaluated after the ambient deformation. -/
def AbsorbingSurface (R z : ℝ → ℝ → ℝ) : Prop :=
  Nonempty (GrazingWall (core R z)) ∧
    ∃ w : ExitChart (core R z) (Forms.torusMap R z) wallCell, ∃ N J, w.Outward N J

theorem corrected_surface {Ψ : Space ≃ₜ Space} (reg : RegularMove Ψ)
    (i : CurvedFace) (oi : i.Outward (core i.R i.z)) {R z : ℝ → ℝ → ℝ}
    (map : ∀ u, Ψ (i.toTestFace.map u) = Forms.torusMap R z u)
    (dom : Ψ '' core i.R i.z = core R z) : AbsorbingSurface R z := by
  unfold AbsorbingSurface
  rw [← dom,← show movedPoint Ψ i = Forms.torusMap R z from funext map]
  obtain ⟨g⟩ := torus_grazing i oi
  exact ⟨⟨GrazingWall.move reg g⟩,moved_exit reg i oi,_,_,moved_outward reg i oi⟩

/-- The two interfaces of the finite-coil solution both admit the full
first-hit change of variables. The inner domain has a vacuum field. -/
theorem coil_equilibrium_wall (μ p q τ : ℝ) (hp : 0 < μ) (pq : q < p)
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
            AbsorbingSurface v.R v.z ∧ AbsorbingSurface v.S v.w := by
  obtain ⟨l,_,_,_,K,pl,_,_,cp,i,o,⟨_,_,_,r⟩,_,_,_,N,m,ok,go⟩ :=
    coil_equilibrium_weak μ p q τ hp pq qh pt
  refine ⟨l,K,pl,cp,N,m,ok,?_⟩
  filter_upwards [go] with ρ h
  obtain ⟨amps,nz,pv,j,A,B,D,F,v,e,_,_,_,_,_,_,⟨Ψ,reg,_,_,mi,mo,ei,eo,_⟩,
    bal,_,_,_,_,_,_,vac,_⟩ := h
  exact ⟨amps,nz,pv,j,A,B,D,F,v,e,bal,vac,corrected_surface reg i r.oi mi ei,
    corrected_surface reg o r.oo mo eo⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
