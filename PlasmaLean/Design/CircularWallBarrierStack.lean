/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallClockExterior
public import PlasmaLean.Design.CircularWallOrientedEndpoints

/-! # Exterior magnetic barriers attached to the same vacuum continuation -/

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

def Barriers (i : ClockFace) (U : Set Space) :=
  ∀ V : Set Space, IsOpen V → range i.toTestFace.map ⊆ V → V ⊆ U →
    ∃ k : ℝ, |k| = 1 ∧ ∀ τ : ℝ, 0 < τ → ∃ β Y, ClockLaunch i V k τ β Y ∧
      ∀ j : ℤ, SweptTorus V i.Y (i.sectionChart ∘ Y) (2*π*β) j ∧
        Disjoint (sweepRange i.Y (i.sectionChart ∘ Y) (2*π*β) j) (closure (core i.R i.z))

theorem Barriers.nested {i : ClockFace} {U : Set Space} (h : Barriers i U)
    {V : Set Space} (op : IsOpen V) (sub : range i.toTestFace.map ⊆ V) (inc : V ⊆ U) :
    ∃ (R z : ℝ → ℝ → ℝ) (α : ℝ), Irrational α ∧
      (∀ L : ℝ, 0 < L → FieldTorus (L • i.Y) R z α) ∧ EmbeddedTorus R z ∧
      AnalyticOnNhd ℝ (torusMap R z) univ ∧ range (torusMap R z) ⊆ V ∧
      closure (core i.R i.z) ⊆ core R z := by
  obtain ⟨_,_,go⟩ := h V op sub inc
  obtain ⟨β,Y,_,get⟩ := go 1 one_pos
  obtain ⟨⟨irr,tor,_,_,emb,an,inside⟩,apart⟩ := get 0
  refine ⟨_,_,_,irr,tor,emb,an,inside,?_⟩
  by_cases ne : (core i.R i.z).Nonempty
  · exact nest_core i.emb emb ne apart
  · simp [Set.not_nonempty_iff_eq_empty.mp ne]

def BarrierStack (R z S w : ℝ → ℝ → ℝ) (F G : Space → Space) (L μ p q H x b : ℝ) :=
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
        Barriers i.toClockFace U ∧ i.Outward (core S w) ∧ i.GraphPair (L • W) U ∧
        ∃ a : WindingTrace i.toTestFace.map (G ∘ i.toTestFace.map) t x r b,
          ∀ y, W (i.toTestFace.map y) = a.X y

theorem OrientedStack.barriers {R z S w : ℝ → ℝ → ℝ} {F G : Space → Space}
    {L μ p q H x b ι : ℝ} {V : Set Space}
    (o : OrientedStack R z S w F G L μ p q H x b)
    (c : CurvedStack R z S w V F G L μ p q H x b)
    (tor : FieldTorus (L • G) S w ι) (pl : 0 < L)
    (freq : ∃ γ : ℝ, 0 < γ ∧ x ∈ CoilControl.retained γ 3) :
    BarrierStack R z S w F G L μ p q H x b := by
  obtain ⟨_,_,_,dom,_⟩ := c
  obtain ⟨δ,W,pd,vac,per,tr,eq,t,r,pr,jump,i,hx,hy,hw,hl,ran,rad,other⟩ := o
  refine ⟨δ,W,pd,vac,per,tr,eq,t,r,pr,jump,i,hx,hy,hw,hl,ran,rad,?_,other⟩
  have co : IsCompact (closure (core i.R i.z)) := by
    unfold TestFace.map at ran
    unfold core
    rw [ran]
    exact dom.co
  have vw : VacuumField (thickening δ (range (torusMap S w))) i.Y := by
    rw [hy]
    simpa only [inv_smul_smul₀ pl.ne'] using vac.smul L⁻¹
  obtain ⟨γ,pg,m⟩ := freq
  intro U op sub inc
  exact clock_exterior i.toClockFace (rad tor.R_pos) (vw.mono op inc) sub co pg (by rwa [hw])

end Persist

end PlasmaLean.Circular.Construction.Flow
