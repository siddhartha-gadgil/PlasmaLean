/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPhysicalForm
public import PlasmaLean.Theory.Kinetic.GuidingCentreLittlejohn

/-! # Curl of the parallel part of the guiding-centre one-form -/

public section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open PlasmaLean.Fields PlasmaLean.Kinetic.GCLittlejohn
open scoped RealInnerProductSpace
variable {p : Poly}
local notation "State" => Euclid3 × ℝ

theorem triple_curl (L : Euclid3 →L[ℝ] Euclid3) (v w : Euclid3) :
    triple (curl L) v w = ⟪L v,w⟫ - ⟪L w,v⟫ := by
  have key (u : Euclid3) :
      L u = u 0 • L (basis 0) + u 1 • L (basis 1) + u 2 • L (basis 2) := by
    conv_lhs => rw [show u = u 0 • basis 0 + u 1 • basis 1 + u 2 • basis 2 by
      ext i; fin_cases i <;> simp]
    simp only [map_add,map_smul]
  obtain ⟨a,b,c⟩ := curl_coords L
  rw [triple,a,b,c,key v,key w]
  simp only [inner_add_left,PiLp.smul_apply,smul_eq_mul,PiLp.inner_apply,Fin.sum_univ_three,
    RCLike.inner_apply,conj_trivial]
  ring

theorem momentum_curl (hh : IsHarmonic p) {y : State}
    (hy : y.1 ∈ domain) (ne : target p y.1 ≠ 0) (v w : State) :
    fderiv ℝ (momentum p) y v w - fderiv ℝ (momentum p) y w v =
      triple (curlb (target p) y.1) v.1 w.1 * y.2 +
      v.2*⟪bhat (target p) y.1,w.1⟫ - w.2*⟪bhat (target p) y.1,v.1⟫ := by
  have vac : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
  have db : DifferentiableAt ℝ (bhat (target p)) y.1 := by
    have h := (vac.contDiffOn.contDiffAt (vac.isOpen.mem_nhds hy)).differentiableAt two_ne_zero
    exact ((h.norm ℝ ne).inv (norm_ne_zero_iff.mpr ne)).smul h
  let H := fun x : State => x.2 • bhat (target p) x.1
  have dH := (ContinuousLinearMap.snd ℝ Euclid3 ℝ).hasFDerivAt.smul
    (db.hasFDerivAt.comp y (f := Prod.fst) (ContinuousLinearMap.fst ℝ Euclid3 ℝ).hasFDerivAt)
  have dh : DifferentiableAt ℝ H y := dH.differentiableAt
  have dm := (physical_regular hh hy ne).1.differentiableAt two_ne_zero
  have eq (v w : State) : fderiv ℝ (momentum p) y v w =
      y.2 * ⟪fderiv ℝ (bhat (target p)) y.1 v.1,w.1⟫ + v.2 * ⟪bhat (target p) y.1,w.1⟫ := by
    have e : (fun x => momentum p x w) = fun x => ⟪H x,w.1⟫ := by
      funext x
      rw [momentum_apply]
      simp only [H,bhat,real_inner_smul_left]
      ring
    have h := congrArg (fun f : State → ℝ => fderiv ℝ f y v) e
    rw [fderiv_clm_apply dm (differentiableAt_const w),
      fderiv_inner_apply ℝ dh (differentiableAt_const w.1)] at h
    simp only [fderiv_const_apply, zero_apply,inner_zero_right,
      zero_add,add_apply,ContinuousLinearMap.comp_apply,map_zero,
      ContinuousLinearMap.flip_apply] at h
    rw [h]
    have k : fderiv ℝ H y v =
        y.2 • fderiv ℝ (bhat (target p)) y.1 v.1 + v.2 • bhat (target p) y.1 :=
      congrArg (fun L : State →L[ℝ] Euclid3 => L v) dH.fderiv
    rw [k,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  rw [eq v w,eq w v,curlb,triple_curl]
  ring

end PlasmaLean.Circular.Construction.Flow.PhaseData
