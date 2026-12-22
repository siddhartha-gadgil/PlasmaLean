/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallOuterEstimate

/-! # Outer mass and curvature control on a common conducting wall -/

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

def OuterShells (j : CurvedFace) (p q μ L : ℝ) (i : CurvedFace) (U : Set Space) :=
  let D₁ := core j.R j.z
  let D₂ := core i.R i.z \ D₁
  let F := L • j.X
  let G := L • i.X
  let Y := L • i.Y
  ∀ τ : ℝ, 0 < τ → ∃ d K : ℝ, 0 < d ∧ 0 < K ∧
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
          0 ≤ E ∧ 0 ≤ P ∧ OuterEstimate i Χ E τ K ∧
          Tendsto (fun s => (u s).energy L μ / s^2) (𝓝[≠] 0)
            (𝓝 (E + P + j.term (j.normalSpeed Ψ) + i.term (i.normalSpeed Χ)))

theorem DirectionShells.outer {j i : CurvedFace} {p q μ L : ℝ} {U : Set Space}
    (gs : DirectionShells j p q μ L i U) (pl : 0 < L)
    (oj : j.Outward (core j.R j.z)) (oi : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core j.R j.z) (nest : closure (core j.R j.z) ⊆ core i.R i.z)
    (reg : RegionField (core i.R i.z \ core j.R j.z) (L • i.X)) :
    OuterShells j p q μ L i U := by
  intro τ pt
  obtain ⟨d,C,pd,pc,get⟩ := gs
  have off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map) := by
    apply Disjoint.mono_left _ i.core_off
    apply Subset.trans _ nest
    rw [j.closure_core_eq oj]
    exact subset_union_right
  obtain ⟨s,B,ps,pb,probe⟩ := i.inward_direction oi
    j.emb.periodicTorus.isCompact_range_torusMap.isClosed off
  obtain ⟨S,η,K,pη,pk,ctrl⟩ := i.outer_estimate (show 0 < max B C from pb.trans_le (le_max_left _ _)) pt
  refine ⟨d,K,pd,pk,?_⟩
  intro V op sub inc ε pe ed
  obtain ⟨R,z,α,irr,ret,tori,emb,an,subA,dis,shell,mv,f,hf,slope,graph,img,inj,maps,jac,test⟩ :=
    get S η pη V op sub inc ε pe ed
  refine ⟨R,z,α,irr,ret,tori,emb,an,subA,dis,shell,mv,f,hf,slope,graph,img,inj,maps,jac,?_⟩
  intro Ψ Χ Φ a b c fix meet
  obtain ⟨ej,ei,h,g,ch,cg,move,go⟩ := test Ψ Χ Φ a b c fix meet
  refine ⟨ej,ei,h,g,ch,cg,move,?_⟩
  intro γ pg
  obtain ⟨u,v,b₀,v₀,rate,pr,sample,dir,first,second,data,en,pn,lim⟩ := go γ pg
  refine ⟨u,v,b₀,v₀,rate,pr,first,second,data,en,pn,?_,lim⟩
  have md (k : CurvedFace) : MeasurableSet (core k.R k.z) :=
    (k.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _).measurableSet
  have left := probe _ sdiff_subset ((md i).diff (md j)) L pl reg Χ b
    (j.middle_law i b oj oi axis nest reg)
  obtain ⟨pv,vb,pm,mb,_⟩ := magnetic_majorants Ψ Χ (L • j.X) (L • i.X)
    (core j.R j.z) (core i.R i.z \ core j.R j.z) L ‖v₀‖
  exact ctrl Χ _ s ε b en ps pe (sample.enlarge (mul_le_mul_of_nonneg_left vb pη.le))
    (left.enlarge pb pm ps (le_max_left _ _) mb)
    ((dir ε le_rfl ed).enlarge pc pv pe (le_max_right _ _) vb)

end Persist

end PlasmaLean.Circular.Construction.Flow
