/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphPulseSpatial

/-! # Simultaneous exit control through linearly increasing pulse lengths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist


/-- The same trajectories witness any shorter observation horizon or weaker tolerance. -/
theorem _root_.PlasmaLean.Circular.Liouville.ExitBelow.shorten
    {B : Space → Space} {U : Set Space} {a β L T δ t d : ℝ}
    (x : Liouville.ExitBelow B U a β L T δ) (le : t ≤ T) (bd : δ ≤ d) :
    Liouville.ExitBelow B U a β L t d := by
  obtain ⟨φ,start,ode,bij,go⟩ := x
  refine ⟨φ,start,ode,bij,?_⟩
  intro H ph ht en
  obtain ⟨pos,l⟩ := go H ph (ht.trans le) en
  exact ⟨pos,l.trans_le bd⟩

namespace Persist.InteriorSeed

open CoilControl SmoothBoundary
open scoped Classical

variable {p : Poly} (s : InteriorSeed p)

open Liouville PlasmaLean.Design.ShapedWallSheet


def LinearPair (o : InteriorSeed p) (B : Space → Space) (U : Set Space) : Prop :=
  ∃ R z S w, s.RealizedTorus B R z ∧ o.RealizedTorus B S w ∧
    Disjoint (range (torusMap R z)) (range (torusMap S w)) ∧
    closure (core R z) ⊆ core S w ∧ range (torusMap R z) ⊆ core S w ∧
    core R z ⊂ core S w ∧ closure (core S w) ⊆ U ∧
    ∀ τ : ℝ, 0 < τ → ∀ {ι : Type} [Finite ι] (a β δ : ι → ℝ),
      (∀ i, a i ≠ 0) → (∀ i, 0 < β i) → (∀ i, 0 < δ i) →
      ∀ᶠ L : ℝ in atTop, 0 < L ∧
        let BL := fun x => B (L⁻¹ • x)
        let D := fun x : Space => L • x
        (∀ μ φ ψ : ℝ, 0 < μ →
          EmbeddedCurrentFreeTransform μ BL
            {⟨L • R,L • z,s.ι,φ⟩,⟨L • S,L • w,o.ι,ψ⟩} 0 (1/3)) ∧
        closure (D '' core R z) ⊆ D '' core S w ∧
        range (torusMap (L • R) (L • z)) ⊆ D '' core S w ∧
        D '' core R z ⊂ D '' core S w ∧ closure (D '' core S w) ⊆ D '' U ∧
        ∀ i, ExitBelow BL (D '' core R z) (a i) (β i) 1 (L*τ) (δ i) ∧
          ExitBelow BL (D '' shell R z S w) (a i) (β i) 1 (L*τ) (δ i)


/-- The tori are fixed before choosing the species, tolerances or pulse duration. -/
theorem SpatialPair.linear {s o : InteriorSeed p} {B : Space → Space} {U : Set Space}
    (h : s.SpatialPair o B U) : s.LinearPair o B U := by
  obtain ⟨R,z,S,w,i,j,dis,nest,inner,proper,cl,go⟩ := h
  refine ⟨R,z,S,w,i,j,dis,nest,inner,proper,cl,?_⟩
  intro τ pt ι inst a β δ ha hb pd
  have small : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i, d < δ i :=
    eventually_all.mpr fun i => eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (pd i))
  obtain ⟨d,bd,pos⟩ := (small.and self_mem_nhdsWithin).exists
  obtain ⟨c,pc,ev⟩ := go a β d ha hb pos
  filter_upwards [ev,eventually_ge_atTop (τ/c)] with L hL le
  obtain ⟨pl,tr,inc,sub,prop,cl',bound⟩ := hL
  have time : L*τ ≤ c*L^2 := by
    rw [pow_two,← mul_assoc,mul_comm c L,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ pc).mp le |>.trans_eq (mul_comm L c)) pl.le
  exact ⟨pl,tr,inc,sub,prop,cl',fun r =>
    ⟨(bound r).1.shorten time (bd r).le,(bound r).2.shorten time (bd r).le⟩⟩

end Persist.InteriorSeed
end PlasmaLean.Circular.Construction.Flow
