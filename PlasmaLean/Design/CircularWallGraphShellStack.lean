/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallNormalGraph
public import PlasmaLean.Design.CircularWallReparametrize

/-! # Positive normal graph walls for the same two-sheet equilibrium -/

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

def GraphShells (i : CurvedFace) (U : Set Space) :=
  ∀ V : Set Space, IsOpen V → range i.toTestFace.map ⊆ V → V ⊆ U →
    ∀ ε : ℝ, 0 < ε →
    ∃ (R z : ℝ → ℝ → ℝ) (α : ℝ), Irrational α ∧
      (∃ γ : ℝ, 0 < γ ∧ α ∈ CoilControl.retained γ 3) ∧
      (∀ L : ℝ, 0 < L → FieldTorus (L • i.Y) R z α) ∧ EmbeddedTorus R z ∧
      AnalyticOnNhd ℝ (torusMap R z) univ ∧ range (torusMap R z) ⊆ V ∧
      Disjoint (range (torusMap R z)) (closure (core i.R i.z)) ∧
      WallShell i.toClockFace V R z ∧
      C1Move (sweptMap i.Y i.sectionCurve (2*π*i.ω) 0) (torusMap R z) ε ∧
      ∃ b : Label, Height b ε ∧ (∀ q, ‖fderiv ℝ b q‖ < ε) ∧ range (torusMap R z) = range (fun q => i.tube (b q,q))

def GraphShellStack (R z S w : ℝ → ℝ → ℝ) (F G : Space → Space) (L μ p q H x b : ℝ) :=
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
        Barriers i.toClockFace U ∧ GraphShells i U ∧ i.Outward (core S w) ∧ i.GraphPair (L • W) U ∧
        ∃ a : WindingTrace i.toTestFace.map (G ∘ i.toTestFace.map) t x r b,
          ∀ y, W (i.toTestFace.map y) = a.X y

theorem ShellStack.graphs {R z S w : ℝ → ℝ → ℝ} {F G : Space → Space}
    {L μ p q H x b ι : ℝ}
    (o : ShellStack R z S w F G L μ p q H x b)
    (tor : FieldTorus (L • G) S w ι) (pl : 0 < L) :
    GraphShellStack R z S w F G L μ p q H x b := by
  obtain ⟨δ,W,pd,vac,per,tr,eq,t,r,pr,jump,i,hx,hy,hw,hl,ran,rad,bar,thin,side,other⟩ := o
  refine ⟨δ,W,pd,vac,per,tr,eq,t,r,pr,jump,i,hx,hy,hw,hl,ran,rad,bar,?_,side,other⟩
  have vw : VacuumField (thickening δ (range (torusMap S w))) i.Y := by
    rw [hy]
    simpa only [inv_smul_smul₀ pl.ne'] using vac.smul L⁻¹
  have coreEq : core i.R i.z = core S w := by
    unfold TestFace.map at ran
    unfold core
    rw [ran]
  intro U op sub inc ε pe
  rw [← coreEq] at side
  obtain ⟨η,pη,graph⟩ := i.normal_graph side pe
  obtain ⟨A,c,α,irr,ret,tori,emb,an,subA,dis,shell,mv⟩ := thin U op sub inc _ (lt_min pe pη)
  have relax (r : ℝ) (le : min ε η ≤ r) :
      C1Move (sweptMap i.Y i.sectionCurve (2*π*i.ω) 0) (torusMap A c) r :=
    fun q => ⟨(mv q).1.trans le,(mv q).2.trans le⟩
  refine ⟨A,c,α,irr,ret,tori,emb,an,subA,dis,shell,relax _ (min_le_left _ _),?_⟩
  obtain ⟨px,py⟩ := ClockFace.reflected_periods emb
  have cm := i.toClockFace.reparametrize (rad tor.R_pos) vw (sub.trans inc) emb
    (relax _ (min_le_right _ _))
  rw [← ClockFace.reflected_range] at dis ⊢
  exact graph _ (ClockFace.reflected_smooth an) px py dis cm

end Persist

end PlasmaLean.Circular.Construction.Flow
