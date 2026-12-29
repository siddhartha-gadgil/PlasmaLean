/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterTrack

/-! # Uniform control of radial comparison maps on a full neighborhood -/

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

namespace Homology

open Hyperbolic Interior

namespace Outer

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}


structure Wide (E W : Set Space) (R : ℝ → Space ≃ₜ Space) (V : Space → Space)
    (δ M : ℝ) : Prop extends Ray E W R V δ M where
  band : ∀ s ∈ Ioo (-δ) δ, ∀ x ∈ closure E, V ((1+s) • x) = (1+s) • x

theorem wide (b : IsCompact (closure E)) (o : IsOpen W) (m : closure E ⊆ W) :
    ∃ R V δ M, Wide E W R V δ M := by
  obtain ⟨r,p,l⟩ := b.exists_cthickening_subset_open o m
  have c : IsCompact (closure (cthickening r (closure E))) :=
    b.cthickening.closure
  have v : closure (cthickening r (closure E)) ⊆ W :=
    (closure_minimal Subset.rfl isClosed_cthickening).trans l
  obtain ⟨R,V,d,M,h⟩ := ray c o v
  obtain ⟨L,j⟩ := b.exists_bound_of_continuousOn (continuousOn_id (s := closure E))
  let δ := min d (r/(|L|+1))
  have a : 0 < δ := lt_min h.positive (by positivity)
  have y : Ioo (-δ) δ ⊆ Ioo (-d) d :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have f : closure E ⊆ closure (cthickening r (closure E)) :=
    (self_subset_cthickening _).trans subset_closure
  refine ⟨R,V,δ,M,⟨a,h.smooth,h.supported,h.identity.mono f,h.regular,fun _ k => h.charts _ (y k),
    fun _ k => h.scale _ (y k),h.size,fun _ k => h.small _ (y k)⟩,?_⟩
  intro s hs x hx
  apply h.identity
  apply subset_closure
  apply thickening_subset_cthickening
  apply (mem_thickening_iff_infDist_lt ⟨x,hx⟩).mpr
  apply lt_of_le_of_lt (infDist_le_dist_of_mem hx)
  rw [dist_eq_norm,add_smul,one_smul,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  have g : ‖x‖ ≤ |L|+1 := (j x hx).trans
    ((le_abs_self L).trans (le_add_of_nonneg_right zero_le_one))
  exact (mul_le_mul_of_nonneg_left g (abs_nonneg s)).trans_lt
    ((lt_div_iff₀ (by positivity)).mp ((abs_lt.mpr hs).trans_le (min_le_right _ _)))

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
