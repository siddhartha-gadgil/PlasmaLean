/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallAssembleBulk

/-! # The full three-region bulk limit on a constructed magnetic shell -/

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

def BulkShells (D₁ D₂ : Set Space) (F G : Space → Space) (p q μ L : ℝ) (i : CurvedFace) (U : Set Space) (Y : Space → Space) :=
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
      ∀ Ψ Χ Φ : ℝ → Space ≃ₜ Space, SmoothPath Ψ → SmoothPath Χ → SmoothPath Φ →
        (∀ᶠ s in 𝓝[≠] (0:ℝ),
          Φ s '' range (torusMap R z) = range (torusMap R z)) →
        ∀ γ : ℝ, 1 < γ → ∃ (u : ℝ → ThreeRegions γ) (v : ∀ s : ℝ, ShellL2 (Φ s '' D))
          (b₀ v₀ : ShellL2 D), ⇑b₀ =ᵐ[volume.restrict D] referenceRate Φ Y ∧
          ShellProjection D b₀ v₀ ∧
          PlasmaPath Ψ F D₁ γ p μ (fun s => (u s).core) ∧
          PlasmaPath Χ G D₂ γ q μ (fun s => (u s).shell) ∧
          (∀ᶠ s in 𝓝[≠] (0:ℝ), LeastShell (Φ s '' D) (pushField (Φ s) Y) (v s) ∧
            WeakShell (Φ s '' D) (v s) ∧
            (u s).vacuum.Mapped D (closure (core R z) \ Φ s '' core i.R i.z) Y ∧
            (u s).vacuum.p = 0 ∧ (u s).vacuum.B = (⇑(v s)) ∘ Φ s ∧ (u s).vacuum.X = Y ∘ Φ s ∧
            (u s).vacuum.J = fun y => |(fderiv ℝ (Φ s) y).det|) ∧
          Tendsto (fun s => (u s).bulk L μ / s^2) (𝓝[≠] 0) (𝓝 (((2*π)⁻¹)^2 *
            (plasmaCost Ψ F D₁ γ p μ + plasmaCost Χ G D₂ γ q μ + ‖v₀‖^2) / L^2))

theorem PathShells.bulk {i : CurvedFace} {U : Set Space} {Y F G : Space → Space}
    {R z S w : ℝ → ℝ → ℝ} {p q μ : ℝ} (L : ℝ)
    (gs : PathShells i U Y) (pl : PlasmaPaths R z S w F G p q μ) :
    BulkShells (core R z) (core S w \ core R z) F G p q μ L i U Y := by
  intro V op sub inc ε pe
  obtain ⟨A,c,α,irr,ret,tori,emb,an,subA,dis,shell,mv,f,hf,slope,graph,img,inj,maps,jac,test⟩ :=
    gs V op sub inc ε pe
  refine ⟨A,c,α,irr,ret,tori,emb,an,subA,dis,shell,mv,f,hf,slope,graph,img,inj,maps,jac,?_⟩
  intro Ψ Χ Φ i₁ i₂ i₃ fix γ hg
  obtain ⟨r,t,hr,ht⟩ := pl Ψ Χ i₁ i₂ γ hg
  obtain ⟨u,v,b₀,v₀,rate,pr,data,lim⟩ := test Φ i₃ fix γ μ
  obtain ⟨a,ei,eo,ev,l⟩ := assemble_bulk (L := L)
    (data.mono fun _ h => h.2.2.2.1) hr.2 ht.2 lim
  refine ⟨a,v,b₀,v₀,rate,pr,?_,?_,?_,l⟩
  · simpa only [ei] using hr
  · simpa only [eo] using ht
  · filter_upwards [ev,data] with s he hs
    rw [he]
    exact hs

end Persist

end PlasmaLean.Circular.Construction.Flow
