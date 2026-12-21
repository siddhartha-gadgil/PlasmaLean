/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularIrrationalTorus

/-! # Two disjoint field tori with a positive radial gap -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}


open Forms Contract

theorem attained_radius {R z : ℝ → ℝ → ℝ} {ι ε : ℝ}
    (h : IrrationalTorus p R z ι) (s : ∀ x, torusRadius R z x ∈ Ioo 0 ε) :
    ∃ a, 0 < a ∧ IsLeast (range (torusRadius R z)) a := by
  have compact := (h.2.1 1 one_pos).isCompact_range_torusMap
  obtain ⟨x,⟨u,rfl⟩,min⟩ := compact.exists_isMinOn (range_nonempty _)
    (Metric.continuous_infDist_pt (s := PhaseData.mirrorAxis)).continuousOn
  refine ⟨torusRadius R z u,(s u).1,mem_range_self u,?_⟩
  rintro _ ⟨v,rfl⟩
  exact min (mem_range_self v)

/-- Both surfaces are closed embeddings. Their complete radial ranges
are separated, and the lower radius of each is attained. -/
def SeparatedTori (p : Poly) (ε a : ℝ) : Prop :=
  ∃ (R z S w : ℝ → ℝ → ℝ) (ι κ b : ℝ),
    IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧
    IsLeast (range (torusRadius R z)) a ∧ IsLeast (range (torusRadius S w)) b ∧
    (∀ x, torusRadius R z x < b/2) ∧ (∀ x, torusRadius S w x < ε) ∧
    Disjoint (range (torusMap R z)) (range (torusMap S w))

theorem separated_tori (F : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p)
    {τ : ℝ} (ht : τ ≠ 0) (rot : F.RotatingSections τ) {ε : ℝ} (he : 0 < ε) :
    ∃ a, 0 < a ∧ SeparatedTori p ε a := by
  obtain ⟨S,w,κ,outer,os⟩ := F.small_torus hh hp ht rot he
  obtain ⟨b,bp,bm⟩ := attained_radius outer os
  obtain ⟨R,z,ι,inner,ins⟩ := F.small_torus hh hp ht rot (half_pos bp)
  obtain ⟨a,ap,am⟩ := attained_radius inner ins
  refine ⟨a,ap,R,z,S,w,ι,κ,b,inner,outer,am,bm,fun x => (ins x).2,fun x => (os x).2,?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,e⟩
  have le : b ≤ torusRadius S w y := bm.2 (mem_range_self y)
  have lt := (ins x).2
  unfold torusRadius at lt le
  rw [e] at le
  linarith

end PlasmaLean.Circular.Construction.Flow
