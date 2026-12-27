/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphIdealTraceSymbol

/-! # Tangent frames for displaced pressure interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric
open CoilControl SmoothBoundary
open scoped RealInnerProductSpace

/-- Inverse coefficients for angular fluxes already including the surface density. -/
structure MovedFrame (U V : Plane → Plane) : Prop where
  cu : Continuous U
  cv : Continuous V
  inv : ∀ d : Plane, ∃ r s : Label, ContDiff ℝ 2 r ∧ Periodic r ∧
    ContDiff ℝ 2 s ∧ Periodic s ∧ ∀ q, r q • U q + s q • V q = d

private theorem moved_inverse {U V : Plane → Plane}
    (cu : ContDiff ℝ 2 U) (cv : ContDiff ℝ 2 V)
    (per : ∀ F : Plane → Plane → ℝ, Periodic fun q => F (U q) (V q))
    (det : ∀ q, InvariantGraph.area (U q) (V q) ≠ 0) : MovedFrame U V := by
  refine ⟨cu.continuous,cv.continuous,?_⟩
  intro d
  have cd : ContDiff ℝ 2 (fun q => InvariantGraph.area (U q) (V q)) :=
    (cu.fst.mul cv.snd).sub (cu.snd.mul cv.fst)
  have ca : ContDiff ℝ 2 (fun q => InvariantGraph.area d (V q)) :=
    (contDiff_const.mul cv.snd).sub (contDiff_const.mul cv.fst)
  have cb : ContDiff ℝ 2 (fun q => InvariantGraph.area (U q) d) :=
    (cu.fst.mul contDiff_const).sub (cu.snd.mul contDiff_const)
  refine ⟨_,_,ca.div cd det,per (fun u v => InvariantGraph.area d v / InvariantGraph.area u v),
    cb.div cd det,per (fun u v => InvariantGraph.area u d / InvariantGraph.area u v),?_⟩
  intro q
  have e : InvariantGraph.area (U q) (V q) • d =
      InvariantGraph.area d (V q) • U q + InvariantGraph.area (U q) d • V q := by
    ext <;> simp [InvariantGraph.area] <;> ring
  simp only [Pi.div_apply]
  rw [div_eq_inv_mul,div_eq_inv_mul,mul_smul,mul_smul,← smul_add,← e]
  exact inv_smul_smul₀ (det q) d

private theorem moved_components {K Y : Map3} (ck : ContDiff ℝ 3 K)
    (imm : ∀ z, Function.Injective (fderiv ℝ K z)) (cy : ContDiff ℝ 2 Y)
    (tan : ∀ z, ∃ v, fderiv ℝ K z v = Y z) :
    ∃ U : Plane → Plane, ContDiff ℝ 2 U ∧ ∀ z, fderiv ℝ K z (U z) = Y z := by
  let component := fun (F : Label) (z : Plane) => ⟪surfaceGrad K F z,Y z⟫
  have sm {F : Label} (hf : ContDiff ℝ 3 F) : ContDiff ℝ 2 (component F) :=
    (surfaceGrad_order 2 ck hf imm).inner ℝ cy
  refine ⟨fun z => (component Prod.fst z,component Prod.snd z),
    (sm contDiff_fst).prodMk (sm contDiff_snd),?_⟩
  intro z
  obtain ⟨v,hv⟩ := tan z
  have id (F : Label) : component F z = fderiv ℝ F z v := by
    unfold component
    rw [← hv]
    exact (surfaceGrad_spec (imm z)).2 v
  dsimp only
  rw [id,id,hasFDerivAt_fst.fderiv,hasFDerivAt_snd.fderiv]
  exact hv

theorem moved_jac {K : Map3} (ck : ContDiff ℝ 3 K)
    (imm : ∀ z, Function.Injective (fderiv ℝ K z)) : ContDiff ℝ 2 (faceJac K) := by
  have d : ContDiff ℝ 2 (fderiv ℝ K) := ck.fderiv_right (by norm_num)
  have a := d.clm_apply (contDiff_const (c := ((1,0) : Plane)))
  have b := d.clm_apply (contDiff_const (c := ((0,1) : Plane)))
  exact (((a.inner ℝ a).mul (b.inner ℝ b)).sub ((a.inner ℝ b).pow 2)).sqrt
    (fun q => (surface_gram_pos (imm q)).ne')

/-- Angular components of the area-weighted traces on an immersed torus. -/
theorem TraceGap.moved_frame {K X Y : Map3} {c : ℝ}
    (g : TraceGap X Y c) (pc : 0 < c) (ck : ContDiff ℝ 3 K)
    (imm : ∀ z, Function.Injective (fderiv ℝ K z))
    (cx : ContDiff ℝ 2 X) (cy : ContDiff ℝ 2 Y)
    (tx : ∀ z, ∃ v, fderiv ℝ K z v = X z) (ty : ∀ z, ∃ v, fderiv ℝ K z v = Y z)
    (pk : ∀ t : Plane, t = (2*π,0) ∨ t = (0,2*π) →
      ∀ q, K (q+t) = K q ∧ X (q+t) = X q ∧ Y (q+t) = Y q) :
    ∃ U V : Plane → Plane, MovedFrame U V ∧
      (∀ q, fderiv ℝ K q (U q) = faceJac K q • X q) ∧
      (∀ q, fderiv ℝ K q (V q) = faceJac K q • Y q) := by
  obtain ⟨u,cu,du⟩ := moved_components ck imm cx tx
  obtain ⟨v,cv,dv⟩ := moved_components ck imm cy ty
  let U := fun z => faceJac K z • u z
  let V := fun z => faceJac K z • v z
  have cu' : ContDiff ℝ 2 U := (moved_jac ck imm).smul cu
  have cv' : ContDiff ℝ 2 V := (moved_jac ck imm).smul cv
  have pu (q) : fderiv ℝ K q (U q) = faceJac K q • X q := by unfold U; rw [map_smul,du]
  have pv (q) : fderiv ℝ K q (V q) = faceJac K q • Y q := by unfold V; rw [map_smul,dv]
  refine ⟨U,V,moved_inverse cu' cv' ?_ ?_,pu,pv⟩
  · intro F
    have eq (t : Plane) (ht : t = (2*π,0) ∨ t = (0,2*π)) (q : Plane) :
        F (U (q+t)) (V (q+t)) = F (U q) (V q) := by
      have per (x) := (pk t ht x).1
      have r : fderiv ℝ K (q+t) = fderiv ℝ K q := by rw [← fderiv_comp_add_right,funext per]
      apply congrArg₂ F
      · apply imm q
        rw [pu,← r,pu,jac_per per,(pk t ht q).2.1]
      · apply imm q
        rw [pv,← r,pv,jac_per per,(pk t ht q).2.2]
    constructor
    · intro x y
      simpa using eq (2*π,0) (Or.inl rfl) (x,y)
    · intro x y
      simpa using eq (0,2*π) (Or.inr rfl) (x,y)
  intro q
  have inj (a : Plane) (ha : a.1 • U q + a.2 • V q = 0) : a = 0 := by
    have p : 0 < faceJac K q := Real.sqrt_pos.mpr (surface_gram_pos (imm q))
    have e := congrArg (fderiv ℝ K q) ha
    rw [map_add,map_smul,pu,map_smul,pv,map_zero,smul_comm a.1,smul_comm a.2,
      ← smul_add,smul_eq_zero] at e
    have h := g q a
    rw [e.resolve_left p.ne',norm_zero] at h
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h pc)
  apply frame_det
  · intro l he
    have e := inj (-l,1) (by simp [he])
    simpa using congrArg Prod.snd e
  · intro he
    have e := inj (1,0) (by simp [he])
    simpa using congrArg Prod.fst e

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
