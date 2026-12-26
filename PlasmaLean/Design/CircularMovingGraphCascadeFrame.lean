/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMixedShape

/-! # Finite regularity inversion in the nonlinear conormal frame -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift

open scoped ContDiff




open Metric

variable {U V : Set Space} {f g a u v : Space → ℝ} {T : Space}


variable {n : ℕ}
theorem WindowH.mul_order (h : WindowH U n f) (c : ContDiff ℝ (↑n+1) a) :
    WindowH U n (a*f) := by
  induction n generalizing f a with
  | zero => exact WindowL2.mul h c.continuous
  | succ n ih =>
    have c' : ContDiff ℝ (↑n+1) a := c.of_le (by simp only [Nat.cast_succ]; exact le_self_add)
    refine ⟨ih h.1 c',fun T => ?_⟩
    obtain ⟨u,mu,hu⟩ := h.2 T
    have b : ContDiff ℝ (↑n+1) (fun x => fderiv ℝ a x T) :=
      (c.fderiv_right (by simp)).clm_apply contDiff_const
    exact ⟨_,(ih mu c').add (ih h.1 b),hu.mul h.mem mu.mem
      (c.of_le (by exact_mod_cast (show 2 ≤ n+1+1 by omega)))⟩

theorem VectorH.row_order {w : gradientSpace U} (h : VectorH V n w)
    {Z : Space → Space} (c : ContDiff ℝ (↑n+1) Z) :
    WindowH V n (fun x => ⟪Z x,w.val x⟫) := by
  have b (i : Fin 3) : WindowH V n ((fun x => Z x i) * fun x => ⟪coordVec i,w.val x⟫) :=
    (h _).mul_order ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp c)
  have eq (x : Space) : Z x = Z x 0 • coordVec 0 + Z x 1 • coordVec 1 + Z x 2 • coordVec 2 := by
    ext i
    fin_cases i <;> simp
  refine (congrArg (WindowH V n) ?_).mp (((b 0).add (b 1)).add (b 2))
  funext x
  simp only [Pi.add_apply,Pi.mul_apply]
  conv_rhs => rw [eq,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left]

private theorem spatial_cut {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K Ω : Set Space} (cp : IsCompact K) (op : IsOpen Ω) (sub : K ⊆ Ω)
    {f : Space → E} (sm : ContDiffOn ℝ m f Ω) :
    ∃ g : Space → E, ContDiff ℝ m g ∧ HasCompactSupport g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨δ,pδ,hδ⟩ := cp.exists_cthickening_subset_open op sub
  obtain ⟨χ,smooth,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := m)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' pδ (half_lt_self pδ) K)
  have subχ : tsupport χ ⊆ cthickening δ K := by
    unfold tsupport
    rw [supp]
    exact closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  have comp : HasCompactSupport χ := cp.cthickening.of_isClosed_subset (isClosed_tsupport χ) subχ
  refine ⟨χ • f,contDiff_iff_contDiffAt.mpr ?_,comp.smul_right,?_⟩
  · intro x
    by_cases hx : x ∈ Ω
    · exact (show ContDiff ℝ m χ by simpa using smooth).contDiffAt.smul
        (sm.contDiffAt (op.mem_nhds hx))
    · apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
        (show x ∉ tsupport χ from fun h => hx (hδ (subχ h)))] with y hy
      simp [show χ y = 0 from hy]
  · intro x hx
    have m : x ∈ thickening (δ/2) K := self_subset_thickening (half_pos pδ) K hx
    filter_upwards [isOpen_thickening.mem_nhds m] with y hy
    simp [(one y).mp (thickening_subset_cthickening _ _ hy)]



variable {U K : Set Space} {v : gradientSpace U}

/-- Smooth change of frame on a compact boundary neighborhood, preserving every
represented order of weak differentiation. -/
theorem vectorH_frame_order (mu : MeasurableSet U) (cp : IsCompact K)
    {X Y Z : Space → Space} (cx : ContDiff ℝ (↑n+1) X) (cy : ContDiff ℝ (↑n+1) Y)
    (cz : ContDiff ℝ (↑n+1) Z) (nz : ∀ x ∈ K, ⟪cross (X x) (Y x),Z x⟫ ≠ 0)
    (dx : WindowH (U ∩ K) n (fun x => ⟪X x,v.val x⟫))
    (dy : WindowH (U ∩ K) n (fun x => ⟪Y x,v.val x⟫))
    (dz : WindowH (U ∩ K) n (fun x => ⟪Z x,v.val x⟫)) :
    VectorH (U ∩ K) n v := by
  intro e
  let d := fun x => ⟪cross (X x) (Y x),Z x⟫
  have cd : ContDiff ℝ (↑n+1) d :=
    ((crossBilinear.contDiff.comp cx).clm_apply cy).inner ℝ cz
  let V := {x | d x ≠ 0}
  have op : IsOpen V := isOpen_ne_fun cd.continuous continuous_const
  have sub : K ⊆ V := fun x hx => nz x hx
  have ci : ContDiffOn ℝ (↑n+1) (fun x => (d x)⁻¹) V :=
    cd.contDiffOn.inv (fun _ hx => hx)
  obtain ⟨b,cb,_,eq⟩ := spatial_cut (m := n+1) cp op sub (by simpa using ci)
  have cb : ContDiff ℝ (↑n+1) b := by simpa using cb
  let a := fun x => b x * ⟪cross (Y x) (Z x),e⟫
  let r := fun x => b x * ⟪cross (Z x) (X x),e⟫
  let s := fun x => b x * ⟪cross (X x) (Y x),e⟫
  have ca : ContDiff ℝ (↑n+1) a := cb.mul
    (((crossBilinear.contDiff.comp cy).clm_apply cz).inner ℝ contDiff_const)
  have cr : ContDiff ℝ (↑n+1) r := cb.mul
    (((crossBilinear.contDiff.comp cz).clm_apply cx).inner ℝ contDiff_const)
  have cs : ContDiff ℝ (↑n+1) s := cb.mul
    (((crossBilinear.contDiff.comp cx).clm_apply cy).inner ℝ contDiff_const)
  have d2 := ((dx.mul_order ca).add (dy.mul_order cr)).add (dz.mul_order cs)
  have m := mu.inter cp.measurableSet
  apply d2.restrict_eq m m (Subset.refl _)
  intro x hx
  have h := congrArg (fun z => ⟪z,v.val x⟫) (frame_decompose (X x) (Y x) (Z x) e)
  simp only [inner_add_left,real_inner_smul_left] at h
  simp only [Pi.add_apply,Pi.mul_apply,a,r,s,(eq x hx.2).self_of_nhds,mul_assoc,
    ← mul_add,← h]
  exact (inv_mul_cancel_left₀ (nz x hx.2) _).symm



end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
