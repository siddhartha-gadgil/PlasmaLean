/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureAE
public import Mathlib.Topology.UnitInterval

/-! # Passing from local to global domination on straight segments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology


open Fields

theorem dominated_of_local {A : (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] Space)} {F : ℝ × ℝ → ℝ}
    (loc : ∀ q, ∃ U ∈ 𝓝 q, ∀ x ∈ U, ∀ y ∈ U, ∀ M : ℝ,
      (∀ z ∈ segment ℝ x y, ‖A z (y-x)‖ ≤ M) → F y - F x ≤ M) : Dominated A F := by
  intro x y M major
  choose U hu local_bound using loc
  let p : unitInterval → ℝ × ℝ := fun s => AffineMap.lineMap x y (s : ℝ)
  have cp : Continuous p := by
    simp only [p,AffineMap.lineMap_apply_module']
    fun_prop
  have mem (s : unitInterval) : p s ∈ segment ℝ x y := lineMap_mem_segment ℝ x y s.property
  obtain ⟨t,t0,mono,⟨N,last⟩,cover⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun q => p ⁻¹' interior (U q)) (fun _ => isOpen_interior.preimage cp)
    (fun s _ => mem_iUnion.mpr ⟨p s,mem_interior_iff_mem_nhds.mpr (hu (p s))⟩)
  have step (n : ℕ) : F (p (t (n+1))) - F (p (t n)) ≤ ((t (n+1) : ℝ) - t n)*M := by
    obtain ⟨q,sub⟩ := cover n
    have le := mono (Nat.le_succ n)
    apply local_bound q _ (interior_subset (sub (left_mem_Icc.mpr le)))
      _ (interior_subset (sub (right_mem_Icc.mpr le)))
    intro z hz
    have zmem := (convex_segment x y).segment_subset (mem (t n)) (mem (t (n+1))) hz
    have diff : p (t (n+1)) - p (t n) = ((t (n+1) : ℝ) - t n) • (y-x) := by
      simp [p,AffineMap.lineMap_apply_module',sub_smul]
    have hn : 0 ≤ (t (n+1) : ℝ) - t n := sub_nonneg.mpr le
    rw [diff,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (major z zmem) hn
  have acc (n : ℕ) : F (p (t n)) - F x ≤ (t n : ℝ)*M := by
    induction n with
    | zero => simp [t0,p]
    | succ n ih => linarith [step n]
  simpa [last N le_rfl,p] using acc N

end PlasmaLean.Circular.Construction.Flow
