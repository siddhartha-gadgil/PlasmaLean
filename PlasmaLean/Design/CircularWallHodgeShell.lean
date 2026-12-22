/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallLeastPair

/-! # A weak vacuum minimizer on each displaced shell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData Stress RotationSeries
open scoped Classical

def HodgeShells (i : CurvedFace) (U : Set Space) (Y : Space → Space) :=
  ∀ V : Set Space, IsOpen V → range i.toTestFace.map ⊆ V → V ⊆ U →
    ∀ ε : ℝ, 0 < ε →
    ∃ (R z : ℝ → ℝ → ℝ) (α : ℝ), Irrational α ∧
      (∃ γ : ℝ, 0 < γ ∧ α ∈ CoilControl.retained γ 3) ∧
      (∀ L : ℝ, 0 < L → FieldTorus (L • i.Y) R z α) ∧ EmbeddedTorus R z ∧
      AnalyticOnNhd ℝ (torusMap R z) univ ∧ range (torusMap R z) ⊆ V ∧
      Disjoint (range (torusMap R z)) (closure (core i.R i.z)) ∧
      WallShell i.toClockFace V R z ∧
      C1Move (sweptMap i.Y i.sectionCurve (2*π*i.ω) 0) (torusMap R z) ε ∧
      ∃ b : Label, Height b ε ∧ (∀ q, ‖fderiv ℝ b q‖ < ε) ∧ range (torusMap R z) = range (fun q => i.tube (b q,q)) ∧
      let P := i.tube ∘ stretch b
      let D := closure (core R z) \ core i.R i.z
      P '' cutBox 1 = D ∧ InjOn P (openCell 1) ∧ MapsTo P (cutBox 1) U ∧
      (∀ p ∈ cutBox 1, 0 < boxJac cartEquiv P p) ∧
      ∃ η : ℝ, 0 < η ∧
        ∀ (Φ : Space ≃ₜ Space),
          Φ '' core R z = core R z → Φ '' range (torusMap R z) = range (torusMap R z) →
          ContDiff ℝ 1 Φ →
          (∀ x ∈ D, dist (Φ x) x ≤ η) →
          (∀ x ∈ D, (fderiv ℝ Φ x).det ≠ 0) →
          let B := pushField Φ Y
          ∃ v : ShellL2 (Φ '' D), LeastShell (Φ '' D) B v ∧ WeakShell (Φ '' D) v ∧
            (∀ w : ShellL2 (Φ '' D), LeastShell (Φ '' D) B w → w = v) ∧
            (∫ y in Φ '' D, inner ℝ (v y) (Y y)) = ∫ y in D, ‖Y y‖^2

theorem TrialShells.hodge {i : CurvedFace} {U : Set Space} {Y : Space → Space}
    (gs : TrialShells i U Y) (vac : VacuumField U Y) : HodgeShells i U Y := by
  intro V op sub inc ε pe
  obtain ⟨A,c,α,irr,ret,tori,emb,an,subA,dis,shell,mv,f,hf,slope,graph,img,inj,maps,jac,η,pη,test⟩ :=
    gs V op sub inc ε pe
  let D := closure (core A c) \ core i.R i.z
  have cp := i.compact_shell shell
  have su : D ⊆ U := shell.shell.trans inc
  obtain ⟨δ,pδ,thick⟩ := cp.exists_cthickening_subset_open vac.isOpen su
  refine ⟨A,c,α,irr,ret,tori,emb,an,subA,dis,shell,mv,f,hf,slope,graph,img,inj,maps,jac,
    min η δ,lt_min pη pδ,?_⟩
  intro Φ axis fixed reg near nz B
  have ms : Φ '' D ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact thick (mem_cthickening_of_dist_le _ x _ _ hx (le_min_iff.mp (near x hx)).2)
  obtain ⟨cb,div,_,_,_,_,_,_,_,go⟩ :=
    test Φ axis fixed reg (fun x hx => (le_min_iff.mp (near x hx)).1) nz
  obtain ⟨v,m⟩ := least_shell (cp.image Φ.continuous) cb
  obtain ⟨u,mu,_,eb,ex,ej⟩ := go 2 0
  exact ⟨v,m,m.weak (cp.image Φ.continuous) div,fun _ w => w.unique m,
    m.pair vac ms reg mu eb ex ej⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
