/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallPositiveMass
public import PlasmaLean.Design.CircularWallInnerEstimate

/-! # Two-interface coercivity on a common conducting wall -/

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

def CoerciveShells (j : CurvedFace) (p q μ L : ℝ) (i : CurvedFace) (U : Set Space) (τ : ℝ) :=
  let D₁ := core j.R j.z
  let D₂ := core i.R i.z \ D₁
  let F := L • j.X
  let G := L • i.X
  let Y := L • i.Y
  ∃ d K : ℝ, 0 < d ∧ 0 < K ∧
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
          PlasmaPath Ψ F D₁ γ p μ (fun s => (u s).core) ∧
          PlasmaPath Χ G D₂ γ q μ (fun s => (u s).shell) ∧
          (∀ᶠ s in 𝓝[≠] (0:ℝ), LeastShell (Φ s '' D) (pushField (Φ s) Y) (v s) ∧
            WeakShell (Φ s '' D) (v s) ∧
            (u s).vacuum.Mapped D (closure (core R z) \ Φ s '' core i.R i.z) Y ∧
            (u s).vacuum.p = 0 ∧ (u s).vacuum.B = (⇑(v s)) ∘ Φ s ∧ (u s).vacuum.X = Y ∘ Φ s ∧
            (u s).vacuum.J = fun y => |(fderiv ℝ (Φ s) y).det|) ∧
          let E := normalizeCost L (magneticCost Ψ F D₁ + magneticCost Χ G D₂ + ‖v₀‖^2)
          let P := normalizeCost L (compressionCost Ψ D₁ γ p μ + compressionCost Χ D₂ γ q μ)
          let W := E + P + j.term (j.normalSpeed Ψ) + i.term (i.normalSpeed Χ)
          let A := halfCost (j.coefficients (j.density (j.normalSpeed Ψ))) +
            halfCost (i.coefficients (i.density (i.normalSpeed Χ)))
          0 ≤ E ∧ 0 ≤ P ∧ massAt j Ψ + massAt i Χ ≤ τ*E ∧ E/2 + P ≤ W ∧ A ≤ K*E ∧
          (0 < E ∨ 0 < P ∨ 0 < A ∨ j.normalSpeed Ψ ≠ 0 ∨ i.normalSpeed Χ ≠ 0 →
            0 < W ∧ ∀ᶠ s in 𝓝[≠] (0:ℝ), W/2*s^2 < (u s).energy L μ) ∧
          Tendsto (fun s => (u s).energy L μ / s^2) (𝓝[≠] 0)
            (𝓝 (E + P + j.term (j.normalSpeed Ψ) + i.term (i.normalSpeed Χ)))

theorem OuterShells.coercive {j i : CurvedFace} {p q μ L τ : ℝ} {U : Set Space}
    (gs : OuterShells j p q μ L i U) (ready : Ready j i L) (pt : 0 < τ)
    (inner : InnerEstimate j i (min (τ/2) (1/4))) : CoerciveShells j p q μ L i U τ := by
  obtain ⟨δ,M,pδ,pm,ctrl⟩ := inner
  let r := min (τ/2) (1/4)
  have pr : 0 < r := lt_min (half_pos pt) (by norm_num)
  obtain ⟨d,N,pd,pn,get⟩ := gs (min δ r) (lt_min pδ pr)
  refine ⟨d,M+N,pd,add_pos pm pn,?_⟩
  intro V op sub inc ε pe ed
  obtain ⟨R,z,α,irr,ret,tori,emb,an,subA,dis,shell,mv,f,hf,slope,graph,img,inj,maps,jac,test⟩ :=
    get V op sub inc ε pe ed
  refine ⟨R,z,α,irr,ret,tori,emb,an,subA,dis,shell,mv,f,hf,slope,graph,img,inj,maps,jac,?_⟩
  intro Ψ Χ Φ a b c fix meet
  obtain ⟨ej,ei,h,g,ch,cg,move,go⟩ := test Ψ Χ Φ a b c fix meet
  refine ⟨ej,ei,h,g,ch,cg,move,?_⟩
  intro γ pg
  obtain ⟨u,v,b₀,v₀,rate,proj,first,second,data,en,hp,outer,lim⟩ := go γ pg
  refine ⟨u,v,b₀,v₀,rate,proj,first,second,data,?_⟩
  intro E P W A
  change 0 ≤ E at en
  change 0 ≤ P at hp
  change OuterEstimate i Χ E (min δ r) N at outer
  obtain ⟨_,_,_,mb,_,fb⟩ := magnetic_majorants Ψ Χ (L • j.X) (L • i.X)
    (core j.R j.z) (core i.R i.z \ core j.R j.z) L ‖v₀‖
  have inside : OuterEstimate j Ψ E r M := ctrl Ψ Χ L E ready a b ej fb mb
    (outer.1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) en))
  obtain ⟨am,ac,at'⟩ := inside
  obtain ⟨bm,bc,bt⟩ := outer
  have rr := mul_le_mul_of_nonneg_right (min_le_right δ r) en
  have rt := mul_le_mul_of_nonneg_right (show r ≤ τ/2 from min_le_left _ _) en
  have rq := mul_le_mul_of_nonneg_right (show r ≤ 1/4 from min_le_right _ _) en
  have low : E/2 + P ≤ W := by unfold W; linarith only [at',bt,rr,rq]
  have high : A ≤ (M+N)*E := by rw [add_mul]; exact add_le_add ac bc
  have bd : massAt j Ψ + massAt i Χ ≤ τ*E := by
    unfold massAt
    linarith only [am,bm,rr,rt]
  refine ⟨en,hp,bd,low,high,?_,lim⟩
  intro pos
  have pw : 0 < W := by
    rcases pos with hpos|hpos|hpos|ne
    · linarith only [low,hp,hpos]
    · linarith only [low,en,hpos]
    · have := pos_of_mul_pos_right (hpos.trans_le high) (add_pos pm pn).le
      linarith only [low,hp,this]
    have := positive_magnetic a b pt bd ne
    linarith only [low,hp,this]
  refine ⟨pw,?_⟩
  filter_upwards [lim.eventually (lt_mem_nhds (half_lt_self pw)),self_mem_nhdsWithin]
    with s hs ne
  exact (lt_div_iff₀ (sq_pos_of_ne_zero (show s ≠ 0 from ne))).mp hs

end Persist

end PlasmaLean.Circular.Construction.Flow
