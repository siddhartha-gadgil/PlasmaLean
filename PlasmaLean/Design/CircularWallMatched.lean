/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallShiftTrace
public import PlasmaLean.Design.CircularWallSweepRadius

/-! # Curved stack faces carrying their own straightened winding traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


open Metric Stress PhaseData
open scoped Classical

theorem matched_face {R z : ℝ → ℝ → ℝ} {X Y : Space → Space} {t x r b : ℝ}
    (emb : EmbeddedTorus R z) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (ax : AnalyticOnNhd ℝ (X ∘ torusMap R z) univ)
    (tr : WindingTrace (torusMap R z) (X ∘ torusMap R z) t x r b)
    (pr : 0 < r) (ix : Irrational x) (val : ∀ q, Y (torusMap R z q) = tr.X q)
    (h : WallFrame (torusMap R z) (X ∘ torusMap R z) (Y ∘ torusMap R z)) :
    ∃ i : CurvedFace, i.X = X ∧ i.Y = Y ∧ i.ω = x ∧ i.lower = r ∧
      range i.toTestFace.map = range (torusMap R z) ∧
      ∃ a : WindingTrace i.toTestFace.map (X ∘ i.toTestFace.map) t x r b,
        ∀ q, Y (i.toTestFace.map q) = a.X q := by
  obtain ⟨f,hf,g,ag,right,left,mp⟩ := straight_face_lift emb ak ax tr pr ix val h
  obtain ⟨i,rfl,hx,hy,hw,hl,ran⟩ := hf.curve pr
  refine ⟨i,hx,hy,hw,hl,ran,?_⟩
  rw [mp]
  obtain ⟨a,ea⟩ := shift_trace tr ak pr ag right left
  exact ⟨a,fun q => (val (relabel g q)).trans (congrFun ea.symm q)⟩

theorem CurvedStack.matched {R z S w : ℝ → ℝ → ℝ} {V : Set Space}
    {F G : Space → Space} {L μ p q H x b : ℝ}
    (s : CurvedStack R z S w V F G L μ p q H x b)
    (ak : AnalyticOnNhd ℝ (torusMap S w) univ) (pl : 0 < L) :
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
        ∃ a : WindingTrace i.toTestFace.map (G ∘ i.toTestFace.map) t x r b,
          ∀ y, W (i.toTestFace.map y) = a.X y := by
  obtain ⟨δ,W,pd,dom,_,vg,vac,per,trace,_,frame,⟨o,_,_,ow,_⟩,eq⟩ := s
  refine ⟨δ,W,pd,vac,per,trace,eq,?_⟩
  obtain ⟨t,r,pr,jump,tr,tw⟩ := trace
  have g : VacuumField V G := by
    simpa only [inv_smul_smul₀ pl.ne'] using vg.smul L⁻¹
  have ax : AnalyticOnNhd ℝ (G ∘ torusMap S w) univ :=
    fun y hy => (g.analyticOnNhd _ (dom.outside (mem_range_self y)).1).comp (ak y hy)
  exact ⟨t,r,pr,jump,matched_face dom.outer ak ax tr pr (ow ▸ o.irr) tw frame⟩

end PlasmaLean.Circular.Construction.Flow.Persist
