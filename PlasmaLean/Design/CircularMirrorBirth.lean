/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBirthConstruction
public import PlasmaLean.Theory.Circular.MirrorArclength

/-! # Simple arclength mirrors for launch points throughout the bounce -/

public section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open PlasmaLean.Fields PlasmaLean.Kinetic.GCLittlejohn
open scoped RealInnerProductSpace
variable {p : Poly} {g : Flow p π} {θ : ℝ} (D : PhaseData g θ)

theorem mirror_line (hh : IsHarmonic p) (hp : Seed.Fits p) :
    ∀ᶠ x in 𝓝 (2-cos θ,(0:Plane)), ∀ t ∈ Icc (D.l x) (D.r x),
      target p (linePosition g (t,x.2)) ≠ 0 ∧
      HasDerivAt (fun u => linePosition g (u,x.2))
        (g.flightWeight x t • bhat (target p) (linePosition g (t,x.2))) t := by
  have snd : Tendsto Prod.snd (𝓝 (2-cos θ,(0:Plane))) (𝓝 (0:Plane)) := continuousAt_snd
  filter_upwards [D.near,snd.eventually (line_regular g hh hp 1),snd.eventually g.solution]
    with x hx reg sol t ht
  have mem : t ∈ Ioo (-π) π := ⟨hx.1.trans_le ht.1,ht.2.trans_lt hx.2.2.2.1⟩
  have cp := (reg _ mem).differentiableAt (by simp)
  obtain ⟨dz,hr,ha⟩ := sol.2 _ (Ioo_subset_Icc_self mem)
  let B := target p (linePosition g (t,x.2))
  have pos : 0 < angular t B := lt_trans (by norm_num : (0:ℝ) < 1/2) ha
  have nz : B ≠ 0 := by
    intro h
    simp [h,angular] at pos
  refine ⟨nz,?_⟩
  have e := cp.hasFDerivAt.comp_hasDerivAt (f := fun s => (s,x.2)) t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x.2))
  have eq : arc p (t,g.u x.2 t) = ((1+(g.u x.2 t).1)/angular t B) • B :=
    arc_parallel (p := p) (z := g.u x.2 t) pos
  have w : g.flightWeight x t = ‖arc p (t,g.u x.2 t)‖ := by simp [flightWeight,length,ray]
  rw [linePosition_angle cp dz,eq] at e
  rw [w,eq,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr pos),bhat,smul_smul]
  change HasDerivAt _ ((_ * ‖B‖ * ‖B‖⁻¹) • B) _
  rw [mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr nz),mul_one]
  exact e

private theorem mirror_strength :
    ∀ᶠ x in 𝓝 (2-cos θ,(0:Plane)),
      let H := fun u => ‖target p (linePosition g (u,x.2))‖
      H (D.l x) = x.1 ∧ H (D.r x) = x.1 ∧
      (∀ t ∈ Ioo (D.l x) (D.r x), H t < x.1) ∧
      deriv H (D.l x) < 0 ∧ 0 < deriv H (D.r x) := by
  filter_upwards [D.near] with x hx H
  obtain ⟨_,lo,hi,_,eq,dg,pg,_⟩ := hx
  have lt := lo.trans hi
  let l := D.l x
  let r := D.r x
  let G := fun u => D.G (u,x)
  have b : H = fun t => x.1 - (t-l)*(r-t)*G t := by
    funext t
    have gap : g.energyGap (t,x) = x.1 - H t := by
      simp [energyGap,strength,ray,H,linePosition,field]
    rw [← eq,gap]
    ring
  have d (t : ℝ) (ht : t ∈ Icc l r) :
      deriv H t = -((1*(r-t)+(t-l)*(-1))*G t + (t-l)*(r-t)*deriv G t) := by
    rw [b]
    exact (((((hasDerivAt_id' t).sub_const l).mul
      ((hasDerivAt_id' t).const_sub r)).mul (dg _ ht).hasDerivAt).const_sub x.1).deriv
  have a := left_mem_Icc.mpr lt.le
  have c := right_mem_Icc.mpr lt.le
  refine ⟨by simp [b,l],by simp [b,r],?_,?_,?_⟩
  · intro t ht
    rw [b]
    exact sub_lt_self _ (mul_pos (mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))
      (pg _ (Ioo_subset_Icc_self ht)))
  · rw [d _ a]
    change -((1*(r-l)+(l-l)*(-1))*G l+(l-l)*(r-l)*deriv G l) < 0
    simpa using neg_neg_of_pos (mul_pos (sub_pos.mpr lt) (pg _ a))
  · rw [d _ c]
    change 0 < -((1*(r-r)+(r-l)*(-1))*G r+(r-l)*(r-r)*deriv G r)
    convert mul_pos (sub_pos.mpr lt) (pg _ c) using 1
    unfold l r G
    ring

theorem mirror_birth (hh : IsHarmonic p) (hp : Seed.Fits p) :
    ∀ᶠ x in 𝓝 (2-cos θ,(0:Plane)), ∀ u : ℝ,
      Contract.RegularMirrorBirth (target p) (D.spatial (u,x)) x.1 := by
  filter_upwards [D.near,D.mirror_line hh hp,D.mirror_strength] with x hx line strength u
  obtain ⟨_,lo,hi,_,_,_,_,cw,pw,_⟩ := hx
  obtain ⟨el,er,inside,dl,dr⟩ := strength
  exact mirror_arclength (B := target p) (line := fun t => linePosition g (t,x.2))
    (lo.trans hi) cw pw (fun t ht => (line t ht).1) (fun t ht => (line t ht).2)
    el er inside dl dr (t := D.angle (u,x)) (phase_mem (lo.trans hi) u)

end PlasmaLean.Circular.Construction.Flow.PhaseData
