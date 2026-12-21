/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularThermalConstruction
public import PlasmaLean.Design.CircularArcBounds

/-! # Uniform separation of an invariant boundary from the magnetic axis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

/-- An inner ball in the section and the reverse Grönwall estimate
supply a radius valid on every arc of a closed return boundary. -/
theorem swept_boundary (F : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (nest : F.NestedSections) :
    ∃ (K : Set Plane) (δ : ℝ), SectionRegion K ∧ F.returnMap '' frontier K = frontier K ∧
      0 < δ ∧ ∀ z ∈ frontier K, F.u z 0 = z ∧ ∀ t ∈ Icc 0 (2*π),
        δ ≤ ‖F.u z t‖ ∧ ‖F.u z t‖ < 1/2 ∧
        HasDerivAt (F.u z) (speed p t (F.u z t)) t ∧ 0 < 1+(F.u z t).1 ∧
          1/2 < angular t (target p (position t (F.u z t).1 (F.u z t).2)) := by
  obtain ⟨M,hm,bound⟩ := F.arc_bounds hh hp
  obtain ⟨K,regions,shrink⟩ := nest
  obtain ⟨n,sub⟩ := (shrink _ (F.solution.and
    ((F.small hh hp (1/2) (by norm_num)).and bound))).exists
  obtain ⟨reg,inv,_⟩ := regions n
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp (interior_mem_nhds.mpr reg.around)
  refine ⟨K n,r/M,reg,inv,div_pos hr hm,?_⟩
  intro z hz
  have sep : r ≤ ‖z‖ := by
    by_contra! h
    exact hz.2 (inside (by simpa using h))
  obtain ⟨sol,small,arc⟩ := sub (reg.compact.isClosed.frontier_subset hz)
  refine ⟨sol.1,?_⟩
  intro t ht
  have ht' : t ∈ Icc (-(2*π)) (2*π) := ⟨(neg_nonpos.mpr two_pi_pos.le).trans ht.1,ht.2⟩
  exact ⟨(div_le_iff₀ hm).mpr ((sep.trans (arc t ht).2).trans_eq (mul_comm _ _)),
    small t ht',sol.2 t ht'⟩

end PlasmaLean.Circular.Construction.Flow
