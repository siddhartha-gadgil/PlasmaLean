/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCoercive

/-! # A retained magnetic termination beyond the conducting wall -/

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

theorem CoerciveShells.pair {j i : CurvedFace} {p q μ L τ : ℝ} {U : Set Space}
    (h : CoerciveShells j p q μ L i U τ) (oi : i.Outward (core i.R i.z))
    (op : IsOpen U) (sub : range i.toTestFace.map ⊆ U) (ρ : ℝ) (pr : 0 < ρ) :
  let D₁ := core j.R j.z
  let D₂ := core i.R i.z \ D₁
  let F := L • j.X
  let G := L • i.X
  let Y := L • i.Y
  ∃ d K : ℝ, 0 < d ∧ 0 < K ∧
  ∃ (S w : ℝ → ℝ → ℝ) (β : ℝ), Irrational β ∧
    (∃ γ : ℝ, 0 < γ ∧ β ∈ CoilControl.retained γ 3) ∧
    (∀ l : ℝ, 0 < l → FieldTorus (l • i.Y) S w β) ∧ EmbeddedTorus S w ∧
    AnalyticOnNhd ℝ (torusMap S w) univ ∧ range (torusMap S w) ⊆ U ∧
    Disjoint (range (torusMap S w)) (closure (core i.R i.z)) ∧
    WallShell i.toClockFace U S w ∧
    C1Move (sweptMap i.Y i.sectionCurve (2*π*i.ω) 0) (torusMap S w) ρ ∧
    let V := U ∩ core S w
    ∀ ε : ℝ, 0 < ε → ε < d →
    ∃ (R z : ℝ → ℝ → ℝ) (α : ℝ), Irrational α ∧
      (∃ γ : ℝ, 0 < γ ∧ α ∈ CoilControl.retained γ 3) ∧
      (∀ L : ℝ, 0 < L → FieldTorus (L • i.Y) R z α) ∧ EmbeddedTorus R z ∧
      AnalyticOnNhd ℝ (torusMap R z) univ ∧ range (torusMap R z) ⊆ V ∧
      Disjoint (range (torusMap R z)) (closure (core i.R i.z)) ∧
      closure (core R z) ⊆ core S w ∧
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
            (𝓝 (E + P + j.term (j.normalSpeed Ψ) + i.term (i.normalSpeed Χ))) := by
  obtain ⟨d,K,pd,pk,get⟩ := h
  obtain ⟨S,w,β,ir,ret,field,emb,an,inc,dis,far,mv,_⟩ :=
    get U op sub (Subset.rfl) (min ρ (d/2)) (lt_min pr (half_pos pd))
      ((min_le_right _ _).trans_lt (half_lt_self pd))
  refine ⟨d,K,pd,pk,S,w,β,ir,ret,field,emb,an,inc,dis,far,?_,?_⟩
  · exact fun y => ⟨(mv y).1.trans (min_le_left _ _),(mv y).2.trans (min_le_left _ _)⟩
  intro V ε pe ed
  have vo : IsOpen V := op.inter
    (emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn (circle 0))
  have vi : range i.toTestFace.map ⊆ V := by
    refine subset_inter sub (Subset.trans ?_ far.nested)
    rw [i.closure_core_eq oi]
    exact subset_union_right
  obtain ⟨R,z,α,irr,freq,tori,e,a,s,b,near,rest⟩ := get V vo vi inter_subset_left ε pe ed
  refine ⟨R,z,α,irr,freq,tori,e,a,s,b,?_,near,rest⟩
  intro y hy
  by_cases hy' : y ∈ core i.R i.z
  · exact far.nested (subset_closure hy')
  · exact (near.shell ⟨hy,hy'⟩).2

end Persist

end PlasmaLean.Circular.Construction.Flow
