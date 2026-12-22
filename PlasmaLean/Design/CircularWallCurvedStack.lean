/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCurved

/-! # Realizing a curved exterior face in a straight stack -/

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

open Stress PhaseData
open scoped Classical

theorem TestFace.Realizes.curve {f : TestFace} {K : Map3} {X Y : Space → Space} {x r : ℝ}
    (h : f.Realizes K X Y x r) (pr : 0 < r) :
    ∃ i : CurvedFace, i.toTestFace = f ∧ i.X = X ∧ i.Y = Y ∧ i.ω = x ∧ i.lower = r ∧
      range i.toTestFace.map = range K := by
  obtain ⟨c,e,hx,hy,hω,hr,ran⟩ := h.clock pr
  obtain ⟨i,rfl⟩ := c.curve
  exact ⟨i,e,hx,hy,hω,hr,ran⟩

def CurvedStack (R z S w : ℝ → ℝ → ℝ) (V : Set Space) (F G : Space → Space)
    (L μ P Q H x b : ℝ) :=
  let K := torusMap S w
  ∃ (δ : ℝ) (W : Space → Space), 0 < δ ∧
    let U := thickening δ (range K)
    StackDomains R z S w domain V U ∧
    VacuumField domain F ∧ VacuumField V (L • G) ∧ VacuumField U (L • W) ∧
    (∀ φ, meridional K (L • W) φ = L*(2*π*b)) ∧
    (∃ t r : ℝ, 0 < r ∧ L^2*t = μ*(Q-H) ∧
      ∃ tr : WindingTrace K (G ∘ K) t x r b, ∀ y, W (K y) = tr.X y) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ z, ∀ l : ℝ, c ≤ ‖W (K z) - l • G (K z)‖) ∧
    WallFrame K (G ∘ K) (W ∘ K) ∧
    (∃ o : CurvedFace, o.X = G ∧ o.Y = W ∧ o.ω = x ∧ range o.toTestFace.map = range K ∧
      o.toTestFace.Realizes K G W x o.lower) ∧
    Equilibrium (core S w ∪ U) μ
      ((core R z).piecewise (fun _ => P) ((core S w).piecewise (fun _ => Q) (fun _ => H)))
      ((core R z).piecewise F ((core S w).piecewise (L • G) (L • W)))

theorem StraightStack.curve {R z S w : ℝ → ℝ → ℝ} {V : Set Space} {F G : Space → Space}
    {L μ P Q H x b : ℝ} (s : StraightStack R z S w V F G L μ P Q H x b) :
    CurvedStack R z S w V F G L μ P Q H x b := by
  obtain ⟨δ,W,pd,dom,vf,vg,vw,period,tr,gap,frame,⟨f,u,pu,h⟩,bal⟩ := s
  obtain ⟨o,rfl,hx,hy,hω,rfl,ran⟩ := h.curve pu
  exact ⟨δ,W,pd,dom,vf,vg,vw,period,tr,gap,frame,⟨o,hx,hy,hω,ran,h⟩,bal⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
