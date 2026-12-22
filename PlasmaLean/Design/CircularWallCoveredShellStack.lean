/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCoverWall
public import PlasmaLean.Design.CircularWallPhysicalPair

/-! # Magnetic walls with a physical vacuum integral identity under fixed flux tests -/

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

def CoveredShells (i : CurvedFace) (U : Set Space) (Y : Space → Space) :=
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
          ContinuousOn B D → ContinuousOn J D → PhysicalPair D P Q Y B J

def CoveredShellStack (R z S w : ℝ → ℝ → ℝ) (F G : Space → Space) (L μ p q H x b : ℝ) :=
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
        Barriers i.toClockFace U ∧ CoveredShells i U (L • W) ∧ i.Outward (core S w) ∧ i.GraphPair (L • W) U ∧
        ∃ a : WindingTrace i.toTestFace.map (G ∘ i.toTestFace.map) t x r b,
          ∀ y, W (i.toTestFace.map y) = a.X y

theorem GraphShellStack.covered {R z S w : ℝ → ℝ → ℝ} {F G : Space → Space}
    {L μ p q H x b : ℝ} (o : GraphShellStack R z S w F G L μ p q H x b) :
    CoveredShellStack R z S w F G L μ p q H x b := by
  obtain ⟨δ,W,pδ,vac,per,tr,eq,t,r,pr,jump,i,hx,hy,hw,hl,ran,rad,bar,gs,side,pair,other⟩ := o
  refine ⟨δ,W,pδ,vac,per,tr,eq,t,r,pr,jump,i,hx,hy,hw,hl,ran,rad,bar,?_,side,pair,other⟩
  have coreEq : core i.R i.z = core S w := by
    unfold TestFace.map at ran
    unfold core
    rw [ran]
  rw [← coreEq] at side
  obtain ⟨a,pa,cover⟩ := i.cover_wall side
  obtain ⟨η,pη,ctrl⟩ := pair
  intro V op sub inc ε pe
  have sub' : range i.toTestFace.map ⊆ V ∩ interior (i.strip a) := by
    rintro _ ⟨q,rfl⟩
    exact ⟨sub (mem_range_self q),mem_interior_iff_mem_nhds.mpr (i.tube_neighbourhood pa q)⟩
  let d := min ε (min a η)
  obtain ⟨A,c,α,irr,ret,tori,emb,an,subA,dis,shell,mv,f,hf,slope,graph⟩ :=
    gs _ (op.inter isOpen_interior) sub' (inter_subset_left.trans inc) d (lt_min pe (lt_min pa pη))
  have relax (v : ℝ) (le : d ≤ v) : Height f v :=
    ⟨hf.reg,hf.px,hf.py,fun q => ⟨(hf.small q).1,(hf.small q).2.trans_le le⟩⟩
  have img := cover (inter_subset_right.trans interior_subset) shell
    (relax a ((min_le_right _ _).trans (min_le_left _ _))) graph
  obtain ⟨inj,maps,jac,test⟩ := ctrl f (relax η ((min_le_right _ _).trans (min_le_right _ _)))
  have le : d ≤ ε := min_le_left _ _
  refine ⟨A,c,α,irr,ret,tori,emb,an,subA.trans inter_subset_left,dis,?_,
    fun q => ⟨(mv q).1.trans le,(mv q).2.trans le⟩,f,relax ε le,fun q => (slope q).trans_le le,graph,img,inj,maps,jac,η,pη,?_⟩
  · obtain ⟨Φ,axis,bound,inner,fix⟩ := shell.ambient
    exact ⟨shell.nested,shell.compact,shell.shell.trans inter_subset_left,
      Φ,axis,bound,inner,fun y hy => fix y (fun m => hy m.1)⟩
  · intro Q ang reg close nz B J cb cj
    rw [← img] at cb cj
    exact (test Q ang reg close nz B J cb cj).physical img

end Persist

end PlasmaLean.Circular.Construction.Flow
