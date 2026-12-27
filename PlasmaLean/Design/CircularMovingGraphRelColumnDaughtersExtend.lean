/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnDaughtersInventory
public import PlasmaLean.Design.CircularMovingGraphRelColumnCellPacket

/-! # Classical laboratory daughter profiles from the common loss and birth process -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Metric Real
open scoped RealInnerProductSpace ContDiff NNReal ENNReal
open Kernel Kernel.Local

variable {b t : ℝ} {F : ℝ → Space → ℝ}

private def flipTen (z : ℝ × Space) := ((10:ℝ)-z.1,z.2)

private theorem flipTen_smooth : ContDiff ℝ 1 flipTen :=
  (contDiff_const.sub contDiff_fst).prodMk contDiff_snd

/-- Extend a pulse by first-order reflection at both endpoints. This preserves
radiality globally even when a laboratory formula is only radial on the pulse. -/
theorem extend_ten (c : ContDiff ℝ 1 (Function.uncurry F))
    {K : Set Space} (k : IsCompact K) (off : ∀ t x, x ∉ K → F t x = 0)
    (r : ∀ t ∈ Icc (0:ℝ) 10, ∀ x y, ‖x‖ = ‖y‖ → F t x = F t y) :
    ∃ G : ℝ → Space → ℝ, ContDiff ℝ 1 (Function.uncurry G) ∧
      HasCompactSupport (Function.uncurry G) ∧
      (∀ t x y, ‖x‖ = ‖y‖ → G t x = G t y) ∧
      ∀ t ∈ Icc (0:ℝ) 10, G t = F t := by
  let A := reflectTime (Function.uncurry F)
  let B := reflectTime (A ∘ flipTen) ∘ flipTen
  let χ : ContDiffBump (5:ℝ) := ⟨6,7,by norm_num,by norm_num⟩
  let G := fun t x => χ t * B (t,x)
  have a : ContDiff ℝ 1 A := reflect_smooth c
  have b : ContDiff ℝ 1 B := (reflect_smooth (a.comp flipTen_smooth)).comp flipTen_smooth
  refine ⟨G,(χ.contDiff.comp contDiff_fst).mul b,?_,?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (χ.hasCompactSupport.isCompact.prod k)
    rintro ⟨t,x⟩ h
    refine ⟨subset_tsupport _ (left_ne_zero_of_mul h),?_⟩
    by_contra u
    exact h (by simp [G,A,B,flipTen,reflectTime,past,off _ x u])
  · intro t x y h
    by_cases z : χ t = 0
    · simp [G,z]
    have u : t ∈ Function.support χ := z
    rw [χ.support_eq,mem_ball_iff_norm,Real.norm_eq_abs] at u
    change |t-5| < 7 at u
    obtain ⟨u₁,u₂⟩ := abs_lt.mp u
    have ar (s : ℝ) (p : -2 < s) (q : s ≤ 10) : A (s,x) = A (s,y) := by
      by_cases m : 0 ≤ s
      · simpa [A,reflectTime,m] using r s ⟨m,q⟩ x y h
      have j := r (-s) (by constructor <;> linarith) x y h
      have g := r (-(2*s)) (by constructor <;> linarith) x y h
      simp [A,reflectTime,m,past,j,g]
    have e : B (t,x) = B (t,y) := by
      by_cases m : 0 ≤ 10-t
      · simpa [B,flipTen,reflectTime,m] using ar t (by linarith) (by linarith)
      have j := ar (10- -(10-t)) (by linarith) (by linarith)
      have g := ar (10- -2*(10-t)) (by linarith) (by linarith)
      simp only [B,flipTen,Function.comp_apply,reflectTime,m,ite_false,past,j,g]
    exact congrArg (χ t * ·) e
  intro t ht
  have h : χ t = 1 := χ.one_of_mem_closedBall (mem_closedBall_iff_norm.mpr (by
    change ‖t-5‖ ≤ 6
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [ht.1,ht.2]))
  funext x
  simp [G,A,B,flipTen,h,reflectTime,ht.1,ht.2,sub_nonneg]
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
