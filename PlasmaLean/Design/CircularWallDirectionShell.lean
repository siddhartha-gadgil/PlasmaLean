/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallVacuumDirection

/-! # Uniform vacuum estimates for the functional of the energy paths -/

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

def DirectionShells (j : CurvedFace) (p q μ L : ℝ) (i : CurvedFace) (U : Set Space) :=
  let D₁ := core j.R j.z
  let D₂ := core i.R i.z \ D₁
  let F := L • j.X
  let G := L • i.X
  let Y := L • i.Y
  ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
  ∀ (S : Finset FaceMode) (η : ℝ), 0 < η →
  ∀ V : Set Space, IsOpen V → range i.toTestFace.map ⊆ V → V ⊆ U →
    ∀ ε : ℝ, 0 < ε → ε < d →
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
      ∀ Ψ Χ Φ : ℝ → Space ≃ₜ Space, SmoothPath Ψ → SmoothPath Χ → SmoothPath Φ →
        (∀ᶠ s in 𝓝[≠] (0:ℝ),
          Φ s '' range (torusMap R z) = range (torusMap R z)) →
        (∀ᶠ s in 𝓝[≠] (0:ℝ),
          Ψ s '' range j.toTestFace.map = Χ s '' range j.toTestFace.map ∧
          Χ s '' range i.toTestFace.map = Φ s '' range i.toTestFace.map) →
        j.normalSpeed Ψ = j.normalSpeed Χ ∧ i.normalSpeed Χ = i.normalSpeed Φ ∧
        ∃ h g : Plane → ℝ → ℝ, GraphHeight j h ∧ GraphHeight i g ∧
        (∀ᶠ s in 𝓝[≠] (0:ℝ),
          Ψ s '' core j.R j.z = j.graphCore (fun a => h a s) ∧
          Χ s '' core j.R j.z = j.graphCore (fun a => h a s) ∧
          Χ s '' core i.R i.z = i.graphCore (fun a => g a s) ∧
          Φ s '' core i.R i.z = i.graphCore (fun a => g a s)) ∧
        ∀ γ : ℝ, 1 < γ → ∃ (u : ℝ → ThreeRegions γ) (v : ∀ s : ℝ, ShellL2 (Φ s '' D))
          (b₀ v₀ : ShellL2 D), ⇑b₀ =ᵐ[volume.restrict D] referenceRate Φ Y ∧
          ShellProjection D b₀ v₀ ∧
          i.Sampling Χ S (η * normalizeCost L (‖v₀‖^2)) ∧
          (∀ r : ℝ, ε ≤ r → r < d →
            DensityFlux (i.density (i.normalSpeed Χ)) i.toTestFace.map (i.Y ∘ i.toTestFace.map)
              C (normalizeCost L (‖v₀‖^2)) 0 r) ∧
          PlasmaPath Ψ F D₁ γ p μ (fun s => (u s).core) ∧
          PlasmaPath Χ G D₂ γ q μ (fun s => (u s).shell) ∧
          (∀ᶠ s in 𝓝[≠] (0:ℝ), LeastShell (Φ s '' D) (pushField (Φ s) Y) (v s) ∧
            WeakShell (Φ s '' D) (v s) ∧
            (u s).vacuum.Mapped D (closure (core R z) \ Φ s '' core i.R i.z) Y ∧
            (u s).vacuum.p = 0 ∧ (u s).vacuum.B = (⇑(v s)) ∘ Φ s ∧ (u s).vacuum.X = Y ∘ Φ s ∧
            (u s).vacuum.J = fun y => |(fderiv ℝ (Φ s) y).det|) ∧
          let E := normalizeCost L (magneticCost Ψ F D₁ + magneticCost Χ G D₂ + ‖v₀‖^2)
          let P := normalizeCost L (compressionCost Ψ D₁ γ p μ + compressionCost Χ D₂ γ q μ)
          0 ≤ E ∧ 0 ≤ P ∧
          Tendsto (fun s => (u s).energy L μ / s^2) (𝓝[≠] 0)
            (𝓝 (E + P + j.term (j.normalSpeed Ψ) + i.term (i.normalSpeed Χ)))

theorem SampleShells.direction {j i : CurvedFace} {p q μ L : ℝ} {U : Set Space}
    (gs : SampleShells j p q μ L i U) (flux : StackFlux j i U L) (pl : 0 < L) :
    DirectionShells j p q μ L i U := by
  obtain ⟨d,C,pd,pc,get⟩ := i.vacuum_direction
  refine ⟨d,C,pd,pc,?_⟩
  intro S η pη V op sub inc ε pe _
  obtain ⟨R,z,α,irr,ret,tori,emb,an,subA,dis,shell,mv,f,hf,slope,graph,img,inj,maps,jac,test⟩ :=
    gs S η pη V op sub inc ε pe
  refine ⟨R,z,α,irr,ret,tori,emb,an,subA,dis,shell,mv,f,hf,slope,graph,img,inj,maps,jac,?_⟩
  intro Ψ Χ Φ a b c fix meet
  obtain ⟨ej,ei,h,g,ch,cg,move,go⟩ := test Ψ Χ Φ a b c fix meet
  refine ⟨ej,ei,h,g,ch,cg,move,?_⟩
  intro γ pg
  obtain ⟨u,v,b₀,v₀,rate,pr,sample,rest⟩ := go γ pg
  have act := (flux R z V α op inc shell emb dis (tori L pl) Ψ Χ Φ a b c fix ej ei b₀ v₀ rate pr).2.2
  refine ⟨u,v,b₀,v₀,rate,pr,sample,?_,rest⟩
  intro r er rd
  apply get r (pe.trans_le er) rd _ _ (i.compact_shell shell) v₀ L pl Χ b act
  rw [← img]
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨bp,bd⟩ := hf.small p.2
  exact ⟨stretch f p,⟨⟨mul_nonneg hp.1.1 bp.le,
    (mul_le_of_le_one_left bp.le hp.1.2).trans (bd.le.trans er)⟩,hp.2⟩,rfl⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
