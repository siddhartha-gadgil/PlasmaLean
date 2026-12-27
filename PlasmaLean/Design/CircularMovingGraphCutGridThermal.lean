/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutGrid
public import PlasmaLean.Design.CircularMovingGraphCutTube
public import PlasmaLean.Design.CircularMovingGraphCutCubeBound

/-! # Four thermal species on the unit grid -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Cuts


open Cuts.Cube Bath.Burn.Retain Metric

/-- Measuring the four species in every cell of the fixed grid. -/
def thermalGrid (k : Finset (Fin 3 → ℤ)) (ρ : Fin 4 → ℝ → Space → ℝ)
    (J : Fin 4 → ℝ → Space → Space) (X : ℝ → Space → ℝ) :
    Correction ((Fin 3 → ℤ) × Fin 4) where
  k := k ×ˢ Finset.univ
  c i := ⟨unitCube i.1,ρ i.2,J i.2⟩
  X := X

variable {E W D A O B bad : Set Space} {k : Finset (Fin 3 → ℤ)}
  {ρ : Fin 4 → ℝ → Space → ℝ} {J : Fin 4 → ℝ → Space → Space} {X : ℝ → Space → ℝ}
  {r R M L N V t : ℝ}

theorem thermalGrid_four : (thermalGrid k ρ J X).Four := by
  classical
  intro x
  let q := (thermalGrid k ρ J X).k.filter fun i => x ∈ ((thermalGrid k ρ J X).c i).F
  change q.card ≤ 4
  have e : q ⊆ ({fun j => ⌊x j⌋} : Finset (Fin 3 → ℤ)) ×ˢ (Finset.univ : Finset (Fin 4)) := by
    intro i hi
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr
      (cube_floor (Finset.mem_filter.mp hi).2).symm,Finset.mem_univ _⟩
  exact (Finset.card_le_card e).trans (by simp)

/-- A diameter margin of two makes each measuring cell meeting the good
region stationary, even on the parts of the cell outside that region. -/
theorem Grid.controlled (g : Grid E W k) (tube : Tube A O B R M L bad)
    (pr : 0 ≤ r) (rg : r + 2 ≤ R) (pv : 0 ≤ V) (pn : 0 ≤ N)
    (disp : Weak W X) (mom : ∀ j, Cube.Moments W V (ρ j) (J j))
    (cap : ∀ j t, t ∈ I → ∀ᵐ x ∂volume.restrict W, ρ j t x ≤ N)
    (quiet : ∀ j t, t ∈ I → ∀ᵐ x ∂volume.restrict W,
      x ∉ cthickening r (frontier (Dilation.back L ⁻¹' A)) →
      x ∉ cthickening r (frontier (Dilation.back L ⁻¹' O)) → J j t x = 0) :
    (thermalGrid k ρ J X).Controlled W bad V N := by
  refine ⟨⟨pv,disp,?_⟩,pn,thermalGrid_four,fun i _ => cap i.2,?_⟩
  · intro i hi
    have h : i.1 ∈ k := (Finset.mem_product.mp hi).1
    exact ⟨g.regular _ h,g.inside _ h,mom _⟩
  intro t ht x hx i hi m
  have h : i.1 ∈ k := (Finset.mem_product.mp hi).1
  change ∀ᵐ y ∂volume.restrict (unitCube i.1), J i.2 t y = 0
  filter_upwards [ae_restrict_mem (g.regular _ h).op.measurableSet,
    (quiet i.2 t ht).filter_mono (ae_mono (Measure.restrict_mono (g.inside _ h) le_rfl))]
    with y hy q
  have b : ∀ S : Set Space, cthickening R S ⊆ bad → y ∉ cthickening r S := by
    intro S sub e
    exact hx (sub (cthickening_mono (show 2+r ≤ R by linarith) S
      (cthickening_cthickening_subset (by norm_num : (0:ℝ) ≤ 2) pr S
        (mem_cthickening_of_dist_le _ y _ _ e (g.diam _ h x m y hy)))))
  exact q (b _ tube.inner) (b _ tube.outer)
