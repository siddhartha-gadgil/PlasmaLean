/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSplitCost
public import PlasmaLean.Design.CircularWallMatchRate
public import PlasmaLean.Design.CircularWallNormalRate

/-! # Energy expressed through the two physical normal speeds -/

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

def RateShells (j : CurvedFace) (p q μ L : ℝ) (i : CurvedFace) (U : Set Space) :=
  let D₁ := core j.R j.z
  let D₂ := core i.R i.z \ D₁
  let F := L • j.X
  let G := L • i.X
  let Y := L • i.Y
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

theorem EnergyShells.rates {j i : CurvedFace} {p q μ L : ℝ} {U : Set Space}
    (gs : EnergyShells j p q μ L i U)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (pm : 0 < μ)
    (aj : circle 0 ∈ core j.R j.z) (ai : circle 0 ∈ core i.R i.z) :
    RateShells j p q μ L i U := by
  intro V op sub inc ε pe
  obtain ⟨R,z,α,irr,ret,tori,emb,an,subA,dis,shell,mv,f,hf,slope,graph,img,inj,maps,jac,test⟩ :=
    gs V op sub inc ε pe
  refine ⟨R,z,α,irr,ret,tori,emb,an,subA,dis,shell,mv,f,hf,slope,graph,img,inj,maps,jac,?_⟩
  intro Ψ Χ Φ a b c fix meet
  obtain ⟨h,ch,rh,j₁⟩ := j.closest_graph a aj
  obtain ⟨g,cg,rg,i₁⟩ := i.closest_graph b ai
  have j₂ := j.common_core_motion a b aj (meet.mono fun _ e => e.1)
  have i₂ := i.common_core_motion b c ai (meet.mono fun _ e => e.2)
  have move := ((j₁.and j₂).and (i₁.and i₂)).mono fun _ e =>
    And.intro e.1.1 (And.intro (e.1.2.symm.trans e.1.1) (And.intro e.2.1 (e.2.2.symm.trans e.2.1)))
  have speed (k : CurvedFace) {Ω : ℝ → Space ≃ₜ Space} (m : SmoothPath Ω) :
      k.normalSpeed Ω = fun q => (graphRate (k.closestHeight Ω) q : ℂ) := by
    funext q
    rw [k.normal_rate m]
    rfl
  refine ⟨?_,?_,h,g,ch,cg,move,?_⟩
  · rw [speed j a,speed j b,j.match_rate (meet.mono fun _ e => e.1) a b]
  · rw [speed i b,speed i c,i.match_rate (meet.mono fun _ e => e.2) b c]
  intro γ pg
  obtain ⟨u,v,b₀,v₀,rate,pr,first,second,data,lim⟩ := test Ψ Χ Φ a b c fix h g ch cg move γ pg
  obtain ⟨pe,pp,eq⟩ := split_cost Ψ Χ (L • j.X) (L • i.X) (core j.R j.z)
    (core i.R i.z \ core j.R j.z) γ p q μ L ‖v₀‖ hp hq pm pg
  refine ⟨u,v,b₀,v₀,rate,pr,first,second,data,pe,pp,?_⟩
  unfold graphTerm at lim
  rw [eq,rh,rg] at lim
  rw [speed j a,speed i b]
  exact lim

end Persist

end PlasmaLean.Circular.Construction.Flow
