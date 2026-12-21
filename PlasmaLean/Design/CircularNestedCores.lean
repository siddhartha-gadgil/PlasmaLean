/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularConfiningCore

/-! # Nested open regions and particle confinement in the inner region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Contract Forms Fields
variable {p : Poly}


variable {R z S w : ℝ → ℝ → ℝ} {a b ε ι κ : ℝ}

structure NestedCores (B : Euclid3 → Euclid3) (R z S w : ℝ → ℝ → ℝ) (a b ε : ℝ) : Prop where
  inner : ConfiningCore B R z a (b/2)
  outer : ConfiningCore B S w b ε
  closure_inside : closure (core R z) ⊆ core S w
  surface_inside : range (torusMap R z) ⊆ core S w
  strict : core R z ⊂ core S w

theorem nested_cores (hh : IsHarmonic p) (inner : IrrationalTorus p R z ι)
    (outer : IrrationalTorus p S w κ) (ap : 0 < a)
    (am : IsLeast (range (torusRadius R z)) a) (bm : IsLeast (range (torusRadius S w)) b)
    (lo : ∀ x, torusRadius R z x < b/2) (hi : ∀ x, torusRadius S w x < ε)
    (small : ε < 1) {L : ℝ} (hl : 0 < L) :
    NestedCores (L • target p) R z S w a b ε := by
  have bp : 0 < b := by
    have bd : a ≤ torusRadius R z 0 := am.2 (mem_range_self _)
    linarith [lo 0]
  have lt := (show b ≤ torusRadius S w 0 from bm.2 (mem_range_self _)).trans_lt (hi 0)
  have i := confining_core hh inner ap am lo (by linarith) hl
  have o := confining_core hh outer bp bm hi small hl
  have inc : closure (core R z) ⊆ core S w := by
    have cl : closure (core R z) ⊆ {x | Metric.infDist x mirrorAxis ≤ b/2} :=
      closure_minimal (fun _ hx => (show Metric.infDist _ mirrorAxis < b/2 from i.outer hx).le)
        (isClosed_le (Metric.continuous_infDist_pt _) continuous_const)
    exact fun _ hx => o.inner (lt_of_le_of_lt (cl hx) (half_lt_self bp))
  have surf : range (torusMap R z) ⊆ core S w := by
    rintro _ ⟨q,rfl⟩
    exact o.inner ((lo q).trans (half_lt_self bp))
  refine ⟨i,o,inc,surf,subset_closure.trans inc,?_⟩
  intro sub
  have q : torusMap R z 0 ∈ range (torusMap R z) := mem_range_self _
  exact pathComponentIn_subset (sub (surf q)) q

def CoreBand (s : BandSpec) (B : Euclid3 → Euclid3) (R z : ℝ → ℝ → ℝ) : Prop :=
  ∀ y ∈ s.reference B, ∀ t ∈ Icc 0 s.horizon, ∀ γ, GCBirthOrbitOn B s.m s.q y γ t →
    (γ t).1 ∈ core R z

theorem WidthBound.core_band {s : BandSpec} {B : Euclid3 → Euclid3} {d : ℝ}
    (h : WidthBound s B d) (i : ConfiningCore B R z a ε) (le : d ≤ a) : CoreBand s B R z := by
  intro y hy t ht γ hγ
  have mem : Metric.infDist (γ t).1 mirrorAxis ∈ reached s B y (Icc 0 s.horizon) :=
    ⟨t,ht,γ,hγ,rfl⟩
  exact i.inner ((((h y hy).2 _ ⟨t,ht⟩ Subset.rfl).2.1 mem).2.trans_le le)

end PlasmaLean.Circular.Construction.Flow.PhaseData
