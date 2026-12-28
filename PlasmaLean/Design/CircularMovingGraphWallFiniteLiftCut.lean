/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteLiftPatches

/-! # Uniform control of a compactly supported lift on one moved torus -/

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
namespace FiniteLift


theorem compact_surface (Ψ : Space ≃ₜ Space) (i : CurvedFace) :
    IsCompact (range (movedPoint Ψ i)) := by
  change IsCompact (range (Ψ ∘ i.toTestFace.map))
  rw [Set.range_comp]
  exact i.emb.periodicTorus.isCompact_range_torusMap.image Ψ.continuous

private theorem uniform_bound {Z : ScalarModes → Space → Space} {S : Set Space}
    (cp : IsCompact S) (loc : ∀ y ∈ S, ∃ B, y ∈ interior (bounded Z B)) :
    ∃ B ≥ (0:ℝ), S ⊆ interior (bounded Z B) := by
  have mono : Monotone (fun B => interior (bounded Z B)) := by
    intro A B ab
    exact interior_mono fun _ hx ξ hξ =>
      (hx ξ hξ).trans (mul_le_mul_of_nonneg_right ab (size_nonneg _ _))
  obtain ⟨B,h⟩ := cp.elim_directed_cover (fun B => interior (bounded Z B))
    (fun _ => isOpen_interior) (fun y hy => mem_iUnion.mpr (loc y hy)) mono.directed_le
  exact ⟨|B|,abs_nonneg B,h.trans (mono (le_abs_self B))⟩

private theorem cutoff {S O : Set Space} (cp : IsCompact S) (op : IsOpen O) (sub : S ⊆ O) :
    ∃ (χ : Space → ℝ) (M : ℝ), 0 ≤ M ∧ ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ O ∧ (∀ x ∈ S, χ x = 1) ∧
      ∀ x ∈ tsupport χ, ‖χ x‖ + ‖fderiv ℝ χ x‖ ≤ M := by
  obtain ⟨δ,pδ,hδ⟩ := cp.exists_cthickening_subset_open op sub
  obtain ⟨χ,smooth,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' pδ (half_lt_self pδ) S)
  have subχ : tsupport χ ⊆ cthickening δ S := by
    unfold tsupport
    rw [supp]
    exact closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  have comp : IsCompact (tsupport χ) := cp.cthickening.of_isClosed_subset (isClosed_tsupport χ) subχ
  have c : ContDiff ℝ 2 χ := by simpa using smooth
  obtain ⟨M,hM⟩ := comp.exists_bound_of_continuousOn
    (c.continuous.norm.add (c.continuous_fderiv (by norm_num)).norm).continuousOn
  refine ⟨χ,|M|,abs_nonneg _,c,comp,subχ.trans hδ,
    fun x hx => (one x).mp (self_subset_cthickening S hx),fun x hx => ?_⟩
  exact (le_abs_self _).trans ((hM x hx).trans (le_abs_self M))

/-- The support can be restricted to an arbitrary prescribed open collar.
The first-derivative bound is uniform in all regular graph labels. -/
theorem single {Ψ : Space ≃ₜ Space} (i : CurvedFace) (reg : RegularMove Ψ)
    {O : Set Space} (op : IsOpen O) (sub : range (movedPoint Ψ i) ⊆ O) :
    ∃ C ≥ (0:ℝ), ∀ f : Label, Regular f → ∃ F : Space → Space,
      ContDiff ℝ 2 F ∧ HasCompactSupport F ∧ tsupport F ⊆ O ∧
      (∀ q, F (movedPoint Ψ i q) = f q • movedNormal Ψ i q) ∧
      ∀ y, ‖F y‖ + ‖fderiv ℝ F y‖ ≤ C * size 1 f := by
  obtain ⟨Z,cz,val,chart⟩ := normal_family i reg
  have cp := compact_surface Ψ i
  obtain ⟨B,pB,region⟩ := uniform_bound (Z := Z) cp (by
    intro y hy
    obtain ⟨A,ca,rep⟩ := chart y hy
    have cn : ContDiff ℝ 2 (movedNormal Ψ i) := (reg.normal_smooth i).of_le (by norm_num)
    exact local_bound ca (cn.contDiffAt.comp y ca) rep)
  obtain ⟨χ,M,pM,cχ,comp,supp,one,bχ⟩ := cutoff cp
    (op.inter isOpen_interior) (subset_inter sub region)
  refine ⟨M*B,mul_nonneg pM pB,fun f u => ?_⟩
  obtain ⟨ξ,rfl⟩ := u.represent
  have ss : tsupport (χ • Z ξ) ⊆ tsupport χ := tsupport_smul_subset_left χ (Z ξ)
  refine ⟨χ • Z ξ,cχ.smul (cz ξ),comp.smul_right,
    fun _ h => (supp (ss h)).1,fun q => ?_,fun y => ?_⟩
  · change χ _ • Z ξ _ = _
    rw [one _ (mem_range_self q),one_smul,val]
  by_cases h : y ∈ tsupport χ
  · have b := interior_subset (s := bounded Z B) (supp h).2 ξ u
    rw [mul_assoc]
    exact (product_cost ((cχ.differentiable (by norm_num)) y)
      (((cz ξ).differentiable (by norm_num)) y)).trans
      (mul_le_mul (bχ y h) b (add_nonneg (norm_nonneg _) (norm_nonneg _)) pM)
  · have e : χ • Z ξ =ᶠ[𝓝 y] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun bad => h (ss bad))
    rw [e.eq_of_nhds,e.fderiv_eq,fderiv_zero,Pi.zero_apply,Pi.zero_apply,norm_zero,
      norm_zero,add_zero]
    exact mul_nonneg (mul_nonneg pM pB) (size_nonneg _ _)

end FiniteLift
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
