/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallStraight

/-! # Matching both straight directions to the equilibrium witness -/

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

def StraightStack (R z S w : ℝ → ℝ → ℝ) (V : Set Space) (F G : Space → Space)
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
    (∃ f : TestFace, ∃ u : ℝ, 0 < u ∧ f.Realizes K G W x u) ∧
    Equilibrium (core S w ∪ U) μ
      ((core R z).piecewise (fun _ => P) ((core S w).piecewise (fun _ => Q) (fun _ => H)))
      ((core R z).piecewise F ((core S w).piecewise (L • G) (L • W)))

theorem straight_stack {p : Poly} {R z S w : ℝ → ℝ → ℝ} {V : Set Space} {G : Space → Space}
    {L μ P Q H x b y β t r : ℝ}
    (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (tr : WindingTrace (torusMap R z) (target p ∘ torusMap R z) t y r β)
    (val : ∀ v, G (torusMap R z v) = tr.X v)
    (pr : 0 < r) (iy : Irrational y) (ix : Irrational x)
    {ν : ℝ} (seed : MarkedSeed (torusMap S w) (G ∘ torusMap S w) ν β)
    (fi : WallFrame (torusMap R z) (target p ∘ torusMap R z) (G ∘ torusMap R z))
    (s : FramedStack R z S w V (L • target p) G L μ P Q H x b) :
    (∃ f : TestFace, f.Realizes (torusMap R z) (target p) G y r) ∧
    StraightStack R z S w V (L • target p) G L μ P Q H x b := by
  obtain ⟨δ,W,pd,d,vf,vg,vw,per,⟨u,k,pk,e,a,h⟩,bd,fo,eq⟩ := s
  obtain ⟨g,hg⟩ := straight_face d.outer seed.ak (by
    rw [← seed.gradient]
    exact gradient_analytic seed.ak seed.af seed.imm) a pk ix h fo
  refine ⟨straight_face d.inner ak ?_ tr pr iy val fi,
    δ,W,pd,d,vf,vg,vw,per,⟨u,k,pk,e,a,h⟩,bd,fo,⟨g,k,pk,hg⟩,eq⟩
  intro q hq
  exact (target_analytic p (d.inside (mem_range_self q)).1).comp (ak q hq)

end Persist

end PlasmaLean.Circular.Construction.Flow
