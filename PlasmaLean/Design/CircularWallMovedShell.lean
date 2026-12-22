/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallComposeJac
public import PlasmaLean.Design.CircularWallMovedDiv

/-! # Physical displacement of the exterior magnetic field -/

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

theorem MatchedSeams.post {P : BoxPoint → Space} (m : MatchedSeams P)
    (Φ : Space ≃ₜ Space) : MatchedSeams (Φ ∘ P) := by
  intro u hu p hp q hq e
  obtain ⟨v,hv,pv,uv⟩ := m u hu p hp q hq (Φ.injective e)
  exact ⟨v,hv,fun x => congrArg Φ (pv x),uv⟩

def MovedPair (D : Set Space) (P : BoxPoint → Space) (Y : Space → Space) (η : ℝ) :=
  ∀ (Φ : Space ≃ₜ Space) (B : Space → Space),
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
      (SameCuts 1 W Z → (∫ y in D, |(fderiv ℝ Φ y).det| * inner ℝ (B (Φ y)) (Y (Φ y))) =
        ∫ y in D, ‖Y y‖^2)

open PhaseData Stress RotationSeries
open scoped Classical

def MovedShells (i : CurvedFace) (U : Set Space) (Y : Space → Space) :=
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
      ∃ η : ℝ, 0 < η ∧ MovedPair D P Y η

theorem ReferenceShells.moved {i : CurvedFace} {U : Set Space} {Y : Space → Space}
    (gs : ReferenceShells i U Y) : MovedShells i U Y := by
  obtain ⟨h,ph,sep⟩ := i.unique_band
  intro V op sub inc ε pe
  obtain ⟨A,c,α,irr,ret,tori,emb,an,subA,dis,shell,mv,f,hf,slope,graph,img,inj,maps,jac,η,pη,test⟩ :=
    gs V op sub inc _ (lt_min pe ph)
  have le : min ε h ≤ ε := min_le_left _ _
  have small (v : ℝ) (l : min ε h ≤ v) : Height f v :=
    ⟨hf.reg,hf.px,hf.py,fun q => ⟨(hf.small q).1,(hf.small q).2.trans_le l⟩⟩
  refine ⟨A,c,α,irr,ret,tori,emb,an,subA,dis,shell,
    fun q => ⟨(mv q).1.trans le,(mv q).2.trans le⟩,f,small ε le,
    fun q => (slope q).trans_le le,graph,img,inj,maps,jac,η,pη,?_⟩
  intro Φ B reg close nz cb div Q
  let P := i.tube ∘ stretch f
  let D := closure (core A c) \ core i.R i.z
  change P '' cutBox 1 = D at img
  change ∀ ψ : Space → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → (∫ y in Φ '' D, fderiv ℝ ψ y (B y)) = 0 at div
  have mem : MapsTo P (cutBox 1) D := by rw [← img]; exact mapsTo_image _ _
  have cp : ContDiff ℝ 1 P :=
    (i.tube_analytic i.normal_analytic).contDiff.comp (stretch_regular hf.reg)
  have cq (p) (hp : p ∈ cutBox 1) : ContDiffAt ℝ 1 Q p :=
    (reg _ (mem hp)).comp p cp.contDiffAt
  have angle : Angles Q := by
    unfold Q
    constructor <;> intros <;> simp only [Function.comp_apply,stretch,hf.px,hf.py,
      i.tube_angles.1,i.tube_angles.2]
  have j (p) (hp : p ∈ cutBox 1) : boxJac cartEquiv Q p =
      boxJac cartEquiv P p * |(fderiv ℝ Φ (P p)).det| :=
    compose_jac (cp.differentiable one_ne_zero p) ((reg _ (mem hp)).differentiableAt one_ne_zero)
  have n (p) (hp : p ∈ cutBox 1) : boxJac cartEquiv Q p ≠ 0 := by
    rw [j p hp]
    exact mul_ne_zero (jac p hp).ne' (abs_ne_zero.mpr (nz _ (mem hp)))
  have dt : ContinuousOn (fderiv ℝ Φ) D :=
    fun x hx => ((reg x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨W,Z,fw,cz,ref,mov,go⟩ := test Q angle cq (fun p hp => close _ (mem hp)) n
    (B ∘ Φ) (fun x => |(fderiv ℝ Φ x).det|) (cb.comp Φ.continuous.continuousOn (mapsTo_image _ _))
    (ContinuousLinearMap.continuous_det.comp_continuousOn dt).abs
  have z (p) (hp : p ∈ cutBox 1) : fderiv ℝ Q p (Z p) = boxJac cartEquiv Q p • B (Q p) := by
    rw [j p hp,mul_smul]
    exact mov p hp
  have im : Q '' cutBox 1 = Φ '' D := by rw [← img,image_image]; rfl
  rw [← im] at div
  have flux := ((i.stretch_seams sep (small h (min_le_right _ _))).post Φ).flux cq n
    (Φ.injective.injOn.comp inj (mapsTo_univ _ _)) div z
  exact ⟨W,Z,fw,⟨cz,flux⟩,ref,z,fun cuts => go flux cuts (Y ∘ Φ) (fun _ _ => rfl)⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
