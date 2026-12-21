/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularIrrationalTorus
public import PlasmaLean.Design.CircularCurrent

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

/-- The two loop angles can be selected separately. The transform
bound and current allowance do not depend on either choice. -/
def PairC1 (p : Poly) (R z S w : ℝ → ℝ → ℝ) (ι κ : ℝ) : Prop :=
  ∀ μ₀ L φ ψ : ℝ, 0 < μ₀ → 0 < L →
    EmbeddedCurrentFreeTransform μ₀ (L • target p)
      {⟨R,z,ι,φ⟩,⟨S,w,κ,ψ⟩} 0 (1/3)

theorem pair_c1 {R z S w : ℝ → ℝ → ℝ} {ι κ : ℝ}
    (hh : IsHarmonic p) (one : IrrationalTorus p R z ι) (two : IrrationalTorus p S w κ) :
    PairC1 p R z S w ι κ := by
  intro μ₀ L φ ψ hp hl
  obtain ⟨_,f,_,_,e,b,⟨Θ,a⟩,_⟩ := one
  obtain ⟨_,g,_,_,d,c,⟨Φ,h⟩,_⟩ := two
  apply embedded_current hh hp hl (by norm_num) (insert_nonempty _ _)
  · intro s hs
    rcases mem_insert_iff.mp hs with rfl|hs
    · exact ⟨f L hl,_,_,Θ,a⟩
    · rw [mem_singleton_iff.mp hs]
      exact ⟨g L hl,_,_,Φ,h⟩
  · intro s hs
    rcases mem_insert_iff.mp hs with rfl|hs
    · exact e
    · rw [mem_singleton_iff.mp hs]
      exact d
  · intro s hs
    rcases mem_insert_iff.mp hs with rfl|hs
    · exact b
    · rw [mem_singleton_iff.mp hs]
      exact c

/-- Both surfaces are closed embeddings. Their complete radial ranges
are separated, and the lower radius of each is attained. -/
def SeparatedTori (p : Poly) (ε a : ℝ) : Prop :=
  ∃ (R z S w : ℝ → ℝ → ℝ) (ι κ b : ℝ),
    IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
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
  refine ⟨a,ap,R,z,S,w,ι,κ,b,inner,outer,pair_c1 hh inner outer,am,bm,fun x => (ins x).2,fun x => (os x).2,?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,e⟩
  have le : b ≤ torusRadius S w y := bm.2 (mem_range_self y)
  have lt := (ins x).2
  unfold torusRadius at lt le
  rw [e] at le
  linarith

end PlasmaLean.Circular.Construction.Flow
