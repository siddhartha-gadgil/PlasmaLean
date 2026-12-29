/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftJetBackground

/-! # Spatial derivatives of the actual fields at paired positions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Drift

open Hyperbolic Interior

/-- Compare Eulerian spatial derivatives evaluated at corresponding
material points. There is no differentiation of the particle map in
the comparison. At a sheet the two ambient field representatives are
kept separate. -/
structure Paired (D : Set Space) (B : Space → Space) (P : ℝ → Space ≃ₜ Space)
    (I : Set ℝ) (ε : ℝ) : Prop extends RestBound D B P I ε where
  shell_jets : ∀ t ∈ I, ∀ x : Space, ∀ i, ∀ w ∈ words 4,
    |Limit.jet (MHD.physical B P t) i w (P t x) - Limit.jet (MHD.quiet B t) i w x| < ε
  core_jets : ∀ t ∈ I, ∀ x ∈ closure D, ∀ F : Space → Space, ∀ i, ∀ w : Limit.Word,
    |Limit.jet (MHD.physical F P t) i w (P t x) - Limit.jet (MHD.quiet F t) i w x| < ε

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}


variable {φ : Space → ℝ} {T L τ ε : ℝ} {c : Space}
  {Z : Space → ℝ → Profile MHD.Index} {P : Space → ℝ → Space ≃ₜ Space}

theorem MovingFamily.paired (d : Cut φ (core v.R v.z) (core v.S v.w))
    (h : MovingFamily v H W μ p q ρ σ γ φ L τ Z P)
    (a : c ∈ closedBall (0:Space) L) (pc : ‖c‖ < ε)
    (r : RestBound (core v.R v.z) v.G (P c) (Icc 0 τ) ε)
    (z : ∀ i, ∀ w ∈ words 4, ∀ t ∈ Icc (-τ) τ, ∀ x ∈ band φ (1/8) (7/8),
      |Limit.jet (Z c t) i w x - Limit.jet (MHD.quiet v.G t) i w x| < ε/2)
    (e : ∀ i, ∀ w ∈ words 4, ∀ t ∈ Icc 0 τ, ∀ x ∈ transition φ,
      |Limit.jet (MHD.quiet v.G t) i w (P c t x) - Limit.jet (MHD.quiet v.G t) i w x| < ε/2) :
    Paired (core v.R v.z) v.G (P c) (Icc 0 τ) ε := by
  have k := uniqueDiffOn_Icc h.positive
  have m := (h.run c a).slice
  refine ⟨r,?_,?_⟩
  · intro t ht x i w hw
    by_cases n : x ∈ transition φ
    · have j := (m t ht).image_transition (mem_image_of_mem _ n)
      have y := (h.layer_eq a ht).eventuallyEq_of_mem (d.testing_open.mem_nhds j)
      rw [MHD.jet_equal y]
      have l : t ∈ Icc (-τ) τ := ⟨(neg_nonpos.mpr h.positive.le).trans ht.1,ht.2⟩
      have b := z i w hw t l _ (testing_sub _ j)
      exact (abs_sub_le _ _ _).trans_lt ((add_lt_add b (e i w hw t ht x n)).trans_eq
        (add_halves ε))
    exact (rigid_bound m d ht (k _ ht) n _ _ _).trans_lt pc
  intro t ht x hx F i w
  have n : x ∉ transition φ := by
    intro l
    have f : φ x = 1 := d.core hx
    linarith only [f,l.2]
  exact (rigid_bound m d ht (k _ ht) n F i w).trans_lt pc

end Drift

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
