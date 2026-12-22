/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallFluxDescent
public import PlasmaLean.Design.CircularWallReferenceDiv
public import PlasmaLean.Design.CircularWallTraceTangent

/-! # Physical vacuum pairing with reference flux tests proved from the equilibrium -/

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

def ReferenceShells (i : CurvedFace) (U : Set Space) (Y : Space → Space) :=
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
      ∃ η : ℝ, 0 < η ∧ ∀ Q : BoxPoint → Space, Angles Q →
        (∀ p ∈ cutBox 1, ContDiffAt ℝ 1 Q p) →
        (∀ p ∈ cutBox 1, dist (Q p) (P p) ≤ η) →
        (∀ p ∈ cutBox 1, boxJac cartEquiv Q p ≠ 0) →
        ∀ (B : Space → Space) (J : Space → ℝ),
          ContinuousOn B D → ContinuousOn J D → ∃ W Z : BoxPoint → BoxPoint,
            BoxFlux 1 W ∧ ContinuousOn Z (cutBox 1) ∧
            (∀ p ∈ cutBox 1, fderiv ℝ P p (W p) = boxJac cartEquiv P p • Y (P p)) ∧
            (∀ p ∈ cutBox 1, fderiv ℝ Q p (Z p) = boxJac cartEquiv P p • J (P p) • B (P p)) ∧
            (FluxTests 1 Z → SameCuts 1 W Z → ∀ X : Space → Space,
              (∀ p ∈ openCell 1, X (P p) = Y (Q p)) →
              (∫ y in D, J y * inner ℝ (B y) (X y)) = ∫ y in D, ‖Y y‖^2)

def ReferenceShellStack (R z S w : ℝ → ℝ → ℝ) (F G : Space → Space) (L μ p q H x b : ℝ) :=
    let K := torusMap S w
    ∃ (δ : ℝ) (W : Space → Space), 0 < δ ∧
      let U := thickening δ (range K)
      VacuumField U (L • W) ∧
      (∀ φ, meridional K (L • W) φ = L*(2*π*b)) ∧
      (∃ t r : ℝ, 0 < r ∧ L^2*t = μ*(q-H) ∧
        ∃ tr : WindingTrace K (G ∘ K) t x r b, ∀ y, W (K y) = tr.X y) ∧
      Equilibrium (core S w ∪ U) μ
        ((core R z).piecewise (fun _ => p) ((core S w).piecewise (fun _ => q) (fun _ => H)))
        ((core R z).piecewise F ((core S w).piecewise (L • G) (L • W))) ∧
      ∃ t r : ℝ, 0 < r ∧ L^2*t = μ*(q-H) ∧
      ∃ i : CurvedFace, i.X = G ∧ i.Y = W ∧ i.ω = x ∧ i.lower = r ∧
        range i.toTestFace.map = range K ∧
        ((∀ a u, 0 < S a u) → ∀ a u, 0 < i.R a u) ∧
        Barriers i.toClockFace U ∧ ReferenceShells i U (L • W) ∧ i.Outward (core S w) ∧ i.GraphPair (L • W) U ∧
        ∃ a : WindingTrace i.toTestFace.map (G ∘ i.toTestFace.map) t x r b,
          ∀ y, W (i.toTestFace.map y) = a.X y

theorem CoveredShellStack.reference {R z S w : ℝ → ℝ → ℝ} {F G : Space → Space}
    {L μ p q H x b : ℝ} (o : CoveredShellStack R z S w F G L μ p q H x b) (pl : 0 < L) :
    ReferenceShellStack R z S w F G L μ p q H x b := by
  obtain ⟨δ,W,pδ,vac,per,tr,eq,t,r,pr,jump,i,hx,hy,hw,hl,ran,rad,bar,gs,side,pair,a,atW⟩ := o
  refine ⟨δ,W,pδ,vac,per,tr,eq,t,r,pr,jump,i,hx,hy,hw,hl,ran,rad,bar,?_,side,pair,a,atW⟩
  have coreEq : core i.R i.z = core S w := by
    unfold TestFace.map at ran
    unfold core
    rw [ran]
  rw [← coreEq] at side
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
  intro Q ang reg close nz B J cb cj
  obtain ⟨U,Z,cu,cz,ref,mov,go⟩ := test Q ang reg close nz B J cb cj
  have wall : WallShell i.toClockFace (thickening δ (range (torusMap S w))) A c := by
    obtain ⟨Φ,axis,bound,inner,fix⟩ := shell.ambient
    exact ⟨shell.nested,shell.compact,shell.shell.trans inc,
      Φ,axis,bound,inner,fun y ey => fix y (fun e => ey (inc e))⟩
  have tan := field_tangent (tori L pl) emb
  rw [hy] at tan
  have div := i.reference_div side wall emb dis vac (i.trace_tangent a atW L) tan
  rw [← img] at div
  have cp : ContDiff ℝ 1 (i.tube ∘ stretch f) :=
    (i.tube_analytic i.normal_analytic).contDiff.comp (stretch_regular hf.reg)
  have flux := (i.stretch_seams sep (small h (min_le_right _ _))).flux
    (fun _ _ => cp.contDiffAt) (fun p hp => (jac p hp).ne') inj div ref
  exact ⟨U,Z,⟨cu,flux⟩,cz,ref,mov,go flux⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
