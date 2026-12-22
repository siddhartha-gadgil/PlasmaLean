/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallPushField
public import PlasmaLean.Design.CircularWallFrozenCuts

/-! # Existence of an admissible solenoidal competitor on the displaced shell -/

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

def TrialShells (i : CurvedFace) (U : Set Space) (Y : Space → Space) :=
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
          ContinuousOn B (Φ '' D) ∧
          (∀ ψ : Space → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
            (∫ y in Φ '' D, fderiv ℝ ψ y (B y)) = 0) ∧
          let Q := Φ ∘ P
          ∃ W Z : BoxPoint → BoxPoint, BoxFlux 1 W ∧ BoxFlux 1 Z ∧
            (∀ p ∈ cutBox 1, fderiv ℝ P p (W p) = boxJac cartEquiv P p • Y (P p)) ∧
            (∀ p ∈ cutBox 1, fderiv ℝ Q p (Z p) = boxJac cartEquiv Q p • B (Q p)) ∧
            (TwoCuts 1 W Z ∧ ∀ γ p : ℝ, ∃ u : RegionStep γ,
              u.Mapped D (closure (core R z) \ Φ '' core i.R i.z) Y ∧
              u.p = p ∧ u.B = B ∘ Φ ∧ u.X = Y ∘ Φ ∧ u.J = fun y => |(fderiv ℝ Φ y).det|)

theorem MappedShells.trial {i : CurvedFace} {U : Set Space} {L : ℝ}
    (gs : MappedShells i U (L • i.Y)) (vac : VacuumField U (L • i.Y))
    (side : i.Outward (core i.R i.z)) (tan : TangentTrace i.R i.z (L • i.Y))
    (pl : 0 < L) : TrialShells i U (L • i.Y) := by
  intro V op sub inc ε pe
  obtain ⟨A,c,α,irr,ret,tori,emb,an,subA,dis,shell,mv,f,hf,slope,graph,img,inj,maps,jac,η,pη,test⟩ :=
    gs V op sub inc ε pe
  let D := closure (core A c) \ core i.R i.z
  let P := i.tube ∘ stretch f
  change P '' cutBox 1 = D at img
  have wall : WallShell i.toClockFace U A c := by
    obtain ⟨Φ,axis,bound,inner,fix⟩ := shell.ambient
    exact ⟨shell.nested,shell.compact,shell.shell.trans inc,
      Φ,axis,bound,inner,fun y ey => fix y (fun e => ey (inc e))⟩
  have div := i.reference_div side wall emb dis vac tan (field_tangent (tori L pl) emb)
  refine ⟨A,c,α,irr,ret,tori,emb,an,subA,dis,shell,mv,f,hf,slope,graph,img,inj,maps,jac,η,pη,?_⟩
  intro Φ axis fixed reg near nz B
  change ∀ x ∈ D, (fderiv ℝ Φ x).det ≠ 0 at nz
  have law := push_law (L • i.Y) nz
  have cb := push_cont reg nz (vac.contDiffOn.continuousOn.mono wall.shell)
  have weak := frozen_div (i.compact_shell wall) Φ _ B reg law div
  obtain ⟨W,Z,w,z,ref,mov,go⟩ := test Φ B axis fixed (fun _ _ => reg.contDiffAt) near nz cb weak
  have cp : ContDiff ℝ 1 P :=
    (i.tube_analytic i.normal_analytic).contDiff.comp (stretch_regular hf.reg)
  have n (p) (hp : p ∈ cutBox 1) : boxJac cartEquiv (Φ ∘ P) p ≠ 0 := by
    rw [compose_jac (cp.differentiable one_ne_zero p) (reg.differentiable one_ne_zero _)]
    exact mul_ne_zero (jac p hp).ne' (abs_ne_zero.mpr (nz _ (img ▸ mem_image_of_mem P hp)))
  rw [← img] at law
  have cuts := frozen_cuts cp reg n law ref mov
  exact ⟨cb,weak,W,Z,w,z,ref,mov,cuts,go cuts⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
