/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMakeRegion
public import PlasmaLean.Design.CircularWallFixedWall
public import PlasmaLean.Design.CircularWallFreeAxis

/-! # The physical vacuum step for fixed-wall displacements -/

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

def MappedShells (i : CurvedFace) (U : Set Space) (Y : Space → Space) :=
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
        ∀ (Φ : Space ≃ₜ Space) (B : Space → Space),
          Φ '' core R z = core R z → Φ '' range (torusMap R z) = range (torusMap R z) →
          (∀ x ∈ D, ContDiffAt ℝ 1 Φ x) →
          (∀ x ∈ D, dist (Φ x) x ≤ η) →
          (∀ x ∈ D, (fderiv ℝ Φ x).det ≠ 0) →
          ContinuousOn B (Φ '' D) →
          (∀ ψ : Space → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
            (∫ y in Φ '' D, fderiv ℝ ψ y (B y)) = 0) →
          let Q := Φ ∘ P
          ∃ W Z : BoxPoint → BoxPoint, BoxFlux 1 W ∧ BoxFlux 1 Z ∧
            (∀ p ∈ cutBox 1, fderiv ℝ P p (W p) = boxJac cartEquiv P p • Y (P p)) ∧
            (∀ p ∈ cutBox 1, fderiv ℝ Q p (Z p) = boxJac cartEquiv Q p • B (Q p)) ∧
            (TwoCuts 1 W Z → ∀ γ p : ℝ, ∃ u : RegionStep γ,
              u.Mapped D (closure (core R z) \ Φ '' core i.R i.z) Y ∧
              u.p = p ∧ u.B = B ∘ Φ ∧ u.X = Y ∘ Φ ∧ u.J = fun y => |(fderiv ℝ Φ y).det|)

theorem MovedShells.mapped {i : CurvedFace} {U : Set Space} {Y : Space → Space}
    (gs : MovedShells i U Y) (vac : VacuumField U Y) : MappedShells i U Y := by
  intro V op sub inc ε pe
  obtain ⟨A,c,α,irr,ret,tori,emb,an,subA,dis,shell,mv,f,hf,slope,graph,img,inj,maps,jac,η,pη,test⟩ :=
    gs V op sub inc ε pe
  let D := closure (core A c) \ core i.R i.z
  have cp := i.compact_shell shell
  have su : D ⊆ U := shell.shell.trans inc
  obtain ⟨δ,pδ,thick⟩ := cp.exists_cthickening_subset_open vac.isOpen su
  refine ⟨A,c,α,irr,ret,tori,emb,an,subA,dis,shell,mv,f,hf,slope,graph,img,inj,maps,jac,
    min η δ,lt_min pη pδ,?_⟩
  intro Φ B axis fixed reg near nz cb div Q
  have ms : Φ '' D ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact thick (mem_cthickening_of_dist_le _ x _ _ hx (le_min_iff.mp (near x hx)).2)
  obtain ⟨W,Z,w,z,ref,mov,go⟩ := test.two_cuts Φ B reg
    (fun x hx => (le_min_iff.mp (near x hx)).1) nz cb div
  refine ⟨W,Z,w,z,ref,mov,?_⟩
  intro cuts γ p
  have cont := vac.contDiffOn.continuousOn
  rw [← fixed_wall_of_core Φ axis]
  exact make_region cp Φ B Y reg nz cb (cont.mono su) (cont.mono ms) (go cuts) γ p

end Persist

end PlasmaLean.Circular.Construction.Flow
