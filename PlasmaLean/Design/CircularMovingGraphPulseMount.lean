/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCartesianTotal

/-! # Geometric dilation of circular winding mounts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped ContDiff Interval

variable {L ρ : ℝ} {K : Set Space}

/-- Dilation preserves separation of sets. -/
theorem disjoint_dilate {S T : Set Space} (pl : 0 < L) (h : Disjoint S T) :
    Disjoint ((fun x => L • x) '' S) ((fun x => L • x) '' T) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  have eq : y = x := by
    simpa only [inv_smul_smul₀ pl.ne'] using congrArg (fun z : Space => L⁻¹ • z) e
  exact disjoint_left.mp h hx (eq ▸ hy)

namespace Mount
variable (m : Mount)

/-- Scale the center and the radius without changing the oriented plane. -/
def dilate (pl : 0 < L) : Mount :=
  { m with y := L • m.y, R := L*m.R, pos := mul_pos pl m.pos }

/-- The angular parameter is unchanged on the central filament. -/
theorem line_dilate (pl : 0 < L) (t : ℝ) :
    (m.dilate pl).line t = L • m.line t := by
  simp only [dilate,line,ringPath,smul_add,smul_smul,mul_assoc]

/-- The meridional disk also scales by the geometric factor. -/
theorem path_dilate (pl : 0 < L) (p : DiskPoint) (t : ℝ) :
    (m.dilate pl).path (L • p) t = L • m.path p t := by
  simp only [dilate,path,bundlePath,ringPath,PiLp.smul_apply,smul_eq_mul,← mul_add,
    smul_add,smul_smul,mul_assoc]

/-- The image of an admissible loop is admissible about the scaled set. -/
theorem loop_dilate (pl : 0 < L) (ok : LoopOK K m.line) :
    LoopOK ((fun x => L • x) '' K) (m.dilate pl).line := by
  have inj : Function.Injective (fun x : Space => L • x) := by
    intro x y e
    simpa only [inv_smul_smul₀ pl.ne'] using congrArg (fun z : Space => L⁻¹ • z) e
  refine ⟨ring_smooth _ _ _ _,ring_periodic _ _ _ _,?_,?_,?_⟩
  · intro t u e
    rw [line_dilate,line_dilate] at e
    exact ok.2.2.1 _ _ (inj e)
  · rintro t ⟨x,hx,e⟩
    rw [line_dilate] at e
    exact ok.2.2.2.1 t (inj e ▸ hx)
  · intro t
    rw [show (m.dilate pl).line = fun u => L • m.line u from funext (m.line_dilate pl)]
    change deriv (L • m.line) t ≠ 0
    rw [((ok.1.differentiable (by simp) t).hasDerivAt.const_smul L).deriv]
    exact smul_ne_zero pl.ne' (ok.2.2.2.2 t)

private theorem compact_line : IsCompact (range m.line) := by
  have eq : range m.line = m.line '' Icc 0 (2*π) := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨t,rfl⟩
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ioc two_pi_pos t 0
    rw [zero_add] at hn
    exact ⟨_,Ioc_subset_Icc_self hn,(ring_periodic m.y m.u m.v m.R).sub_zsmul_eq n⟩
  rw [eq]
  exact isCompact_Icc.image (ring_smooth _ _ _ _).continuous

/-- The entire closed tube is the scaled image of the original tube. -/
theorem tube_dilate (pl : 0 < L) (pr : 0 < ρ) :
    (m.dilate pl).tube (L*ρ) = (fun x => L • x) '' m.tube ρ := by
  have equiv (x : Space) : L • x ∈ (m.dilate pl).tube (L*ρ) ↔ x ∈ m.tube ρ := by
    rw [tube,tube,(m.dilate pl).compact_line.cthickening_eq_biUnion_closedBall (mul_pos pl pr).le,
      m.compact_line.cthickening_eq_biUnion_closedBall pr.le]
    simp only [mem_iUnion,exists_prop,exists_range_iff,mem_closedBall,line_dilate,
      dist_smul₀,Real.norm_eq_abs,abs_of_pos pl,mul_le_mul_iff_right₀ pl]
  ext x
  constructor
  · intro h
    exact ⟨L⁻¹ • x,(equiv _).mp (by rwa [smul_inv_smul₀ pl.ne']),smul_inv_smul₀ pl.ne' _⟩
  · rintro ⟨y,hy,rfl⟩
    exact (equiv y).mpr hy

/-- Positive clearance from the protected set is preserved. -/
theorem clear_dilate (pl : 0 < L) (clear : m.Clear K ρ) :
    (m.dilate pl).Clear ((fun x => L • x) '' K) (L*ρ) := by
  refine ⟨mul_pos pl clear.1,mul_lt_mul_of_pos_left clear.2.1 pl,?_⟩
  rw [tube_dilate _ pl clear.1]
  exact disjoint_dilate pl clear.2.2

end Mount
end PlasmaLean.Circular.CoilControl
