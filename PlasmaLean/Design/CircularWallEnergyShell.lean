/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallBulkShell
public import PlasmaLean.Design.CircularWallGraphEnergy

/-! # The full three-region energy limit on a constructed magnetic shell -/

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

def EnergyShells (j : CurvedFace) (p q μ L : ℝ) (i : CurvedFace) (U : Set Space) :=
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
        ∀ h g : Plane → ℝ → ℝ, GraphHeight j h → GraphHeight i g →
        (∀ᶠ s in 𝓝[≠] (0:ℝ),
          Ψ s '' core j.R j.z = j.graphCore (fun a => h a s) ∧
          Χ s '' core j.R j.z = j.graphCore (fun a => h a s) ∧
          Χ s '' core i.R i.z = i.graphCore (fun a => g a s) ∧
          Φ s '' core i.R i.z = i.graphCore (fun a => g a s)) →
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
          Tendsto (fun s => (u s).energy L μ / s^2) (𝓝[≠] 0) (𝓝 (((2*π)⁻¹)^2 *
            (plasmaCost Ψ F D₁ γ p μ + plasmaCost Χ G D₂ γ q μ + ‖v₀‖^2) / L^2 + graphTerm j h + graphTerm i g))

theorem BulkShells.energy {j i : CurvedFace} {p q μ L t r : ℝ} {U : Set Space}
    (gs : BulkShells (core j.R j.z) (core i.R i.z \ core j.R j.z)
      (L • j.X) (L • i.X) p q μ L i U (L • i.Y))
    (oj : j.Outward (core j.R j.z)) (oi : i.Outward (core i.R i.z))
    (nested : closure (core j.R j.z) ⊆ core i.R i.z) (common : j.Y = i.X)
    (axis : circle 0 ∈ core j.R j.z) (bj : j.Balanced t) (bi : i.Balanced r)
    (pl : 0 < L) (jt : L^2*t = μ*(p-q)) (it : L^2*r = μ*q) :
    EnergyShells j p q μ L i U := by
  intro V op sub inc ε pe
  obtain ⟨R,z,α,irr,ret,tori,emb,an,subA,dis,shell,mv,f,hf,slope,graph,img,inj,maps,jac,test⟩ :=
    gs V op sub inc ε pe
  refine ⟨R,z,α,irr,ret,tori,emb,an,subA,dis,shell,mv,f,hf,slope,graph,img,inj,maps,jac,?_⟩
  intro Ψ Χ Φ i₁ i₂ i₃ fix h g ch cg move γ hg
  obtain ⟨u,v,b₀,v₀,rate,pr,first,second,data,lim⟩ := test Ψ Χ Φ i₁ i₂ i₃ fix γ hg
  refine ⟨u,v,b₀,v₀,rate,pr,first,second,data,?_⟩
  have hj : range j.toTestFace.map ⊆ core i.R i.z :=
    (show range j.toTestFace.map ⊆ closure (core j.R j.z) by
      rw [j.closure_core_eq oj]; exact subset_union_right).trans nested
  have hi : range i.toTestFace.map ⊆ interior (closure (core R z)) := by
    have oc : IsOpen (core R z) :=
      emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
    have hi' : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
      rw [i.closure_core_eq oi]
      exact subset_union_right
    exact (hi'.trans shell.nested).trans (interior_maximal subset_closure oc)
  refine graph_energy j.emb i.emb rfl rfl oj oi (subset_closure.trans nested) common
    isClosed_closure.measurableSet (subset_closure.trans (shell.nested.trans subset_closure))
    axis hj hi bj bi ch cg pl ?_ lim
  filter_upwards [first.1,second.1,data,move] with s hs ht hv hm
  obtain ⟨a,b,c,d⟩ := hm
  obtain ⟨_,_,vm,vp,_⟩ := hv
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hs.2.1,ht.2.1]
    exact jt
  · rw [ht.2.1,vp,sub_zero]
    exact it
  · rw [← a]
    exact hs.1
  · rw [← b,← c,← Set.image_sdiff (Χ s).injective,common]
    exact ht.1
  · rw [← d]
    exact vm

end Persist

end PlasmaLean.Circular.Construction.Flow
