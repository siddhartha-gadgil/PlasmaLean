/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularReducedDrift

/-! # Pullback of the physical parallel velocity covector -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} {g : Flow p π} {θ : ℝ}

open scoped RealInnerProductSpace

namespace PhaseData
variable (D : PhaseData g θ)

def spatial (x : ℝ × ℝ × Plane) := linePosition g (D.angle x,x.2.2)

theorem angle_inside (u : ℝ) : D.angle (u,2-cos θ,0) ∈ Ioo (-π) π := by
  have h := D.near.self_of_nhds
  have b : D.angle (u,2-cos θ,0) ∈ Icc (D.l (2-cos θ,0)) (D.r (2-cos θ,0)) :=
    phase_mem (h.2.1.trans h.2.2.1) u
  exact ⟨h.1.trans_le b.1,b.2.trans_lt h.2.2.2.1⟩

theorem linePosition_smooth (g : Flow p π) (hh : IsHarmonic p) (hp : Seed.Fits p)
    {t : ℝ} (ht : t ∈ Ioo (-π) π) (n : ℕ) : ContDiffAt ℝ n (linePosition g) (t,0) := by
  have cj := g.joint_smooth hh hp ht n
  unfold linePosition position circle
  fun_prop

theorem spatial_smooth (hh : IsHarmonic p) (hp : Seed.Fits p) (u : ℝ) (n : ℕ) :
    ContDiffAt ℝ n D.spatial (u,2-cos θ,0) :=
  (linePosition_smooth g hh hp (D.angle_inside u) n).comp
    (f := fun x : ℝ × ℝ × Plane => (D.angle x,x.2.2)) (u,2-cos θ,0)
    ((D.angle_smooth u n).prodMk contDiffAt_snd.snd)

private theorem components (B : Euclid3) (t : ℝ) :
    B = angular t B • tangent t + Axis.radial t B • circle t + B 2 • coordVec 2 := by
  ext i
  fin_cases i <;> simp [angular,Axis.radial,circle,tangent,coordVec]
  · linear_combination -(B 0) * Real.sin_sq_add_cos_sq t
  · linear_combination -(B 1) * Real.sin_sq_add_cos_sq t

theorem arc_parallel {t : ℝ} {z : Plane} (ha : 0 < angular t (field p (t,z))) :
    arc p (t,z) = ((1+z.1)/angular t (field p (t,z))) • field p (t,z) := by
  let B := field p (t,z)
  change (1+z.1) • tangent t + ((1+z.1)*Axis.radial t B / angular t B) • circle t +
    ((1+z.1)*B 2 / angular t B) • coordVec 2 = ((1+z.1)/angular t B) • B
  have hn : angular t B ≠ 0 := ha.ne'
  calc
    _ = ((1+z.1)/angular t B) •
        (angular t B • tangent t + Axis.radial t B • circle t + B 2 • coordVec 2) := by
      rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,div_mul_cancel₀ _ hn,
        div_mul_eq_mul_div,div_mul_eq_mul_div]
    _ = _ := by rw [← components]

theorem linePosition_angle {t : ℝ} {z : Plane}
    (cp : DifferentiableAt ℝ (linePosition g) (t,z))
    (dz : HasDerivAt (g.u z) (speed p t (g.u z t)) t) :
    fderiv ℝ (linePosition g) (t,z) (1,0) = arc p (t,g.u z t) := by
  have e := cp.hasFDerivAt.comp_hasDerivAt (f := fun s => (s,z)) t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))
  apply e.unique
  have dx : HasDerivAt (fun u => (g.u z u).1) (speed p t (g.u z t)).1 t := dz.fst
  have dy : HasDerivAt (fun u => (g.u z u).2) (speed p t (g.u z t)).2 t := dz.snd
  have d := (((dx.const_add 1).smul (circle_deriv t)).fun_add
    (dy.smul_const (coordVec 2)))
  exact d

private theorem along_field {t : ℝ} {q : ℝ × Plane}
    (cp : DifferentiableAt ℝ (linePosition g) (t,q.2))
    (dz : HasDerivAt (g.u q.2) (speed p t (g.u q.2 t)) t)
    (hr : 0 < 1+(g.u q.2 t).1)
    (ha : 0 < angular t (lineField g (t,q.2))) :
    let B := lineField g (t,q.2)
    ⟪B, fderiv ℝ (linePosition g) (t,q.2) (1,0)⟫ / ‖B‖ = g.flightWeight q t := by
  intro B
  have nz : B ≠ 0 := by
    change 0 < angular t B at ha
    intro h
    simp [h,angular] at ha
  have e : g.flightWeight q t = ‖arc p (t,g.u q.2 t)‖ := by
    simp [flightWeight,length,ray]
  rw [e,linePosition_angle cp dz,arc_parallel (show 0 < angular t (field p (t,g.u q.2 t)) from ha)]
  change ⟪B, ((1+(g.u q.2 t).1)/angular t B) • B⟫ / ‖B‖ =
    ‖((1+(g.u q.2 t).1)/angular t B) • B‖
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,
    abs_of_pos (div_pos hr ha)]
  have : ‖B‖ ≠ 0 := norm_ne_zero_iff.mpr nz
  change 0 < angular t B at ha
  field_simp
  exact (div_self ha.ne').symm

private theorem pullback_at (x v : ℝ × ℝ × Plane)
    (dt : DifferentiableAt ℝ D.angle x)
    (cp : DifferentiableAt ℝ (linePosition g) (D.angle x,x.2.2))
    (he : let y := (D.angle x,x.2.2)
          ⟪lineField g y, fderiv ℝ (linePosition g) y (1,0)⟫ / ‖lineField g y‖ =
            g.flightWeight x.2 y.1) :
    D.velocity x * (⟪lineField g (D.angle x,x.2.2), fderiv ℝ D.spatial x v⟫ /
      ‖lineField g (D.angle x,x.2.2)‖) =
      D.density x * v.1 +
      (D.velocity x * g.flightWeight x.2 (D.angle x) * fderiv ℝ D.angle x (0,1,0)) * v.2.1 +
      D.form x v.2.2 := by
  let Y := fun a : ℝ × ℝ × Plane => (D.angle a,a.2.2)
  let L : ℝ × ℝ × Plane →L[ℝ] Plane :=
    (ContinuousLinearMap.snd ℝ ℝ Plane).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Plane))
  have dy := dt.hasFDerivAt.prodMk (L.hasFDerivAt (x := x))
  have ds : fderiv ℝ D.spatial x v =
      fderiv ℝ (linePosition g) (Y x) (fderiv ℝ D.angle x v,v.2.2) :=
    congrArg (fun A : (ℝ × ℝ × Plane) →L[ℝ] Euclid3 => A v)
      (cp.hasFDerivAt.comp x (f := Y) dy).fderiv
  have da : deriv (phaseAngle (D.l x.2) (D.r x.2)) x.1 = fderiv ℝ D.angle x (1,0,0) :=
    (dt.hasFDerivAt.comp_hasDerivAt (f := fun u => (u,x.2)) x.1
      ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))).deriv
  have e : fderiv ℝ D.angle x v =
      v.1 * fderiv ℝ D.angle x (1,0,0) + v.2.1 * fderiv ℝ D.angle x (0,1,0) +
      fderiv ℝ D.angle x (0,0,v.2.2) := by
    conv => lhs; arg 2; rw [show v = v.1 • ((1,0,0) : ℝ × ℝ × Plane) +
      v.2.1 • ((0,1,0) : ℝ × ℝ × Plane) + (0,0,v.2.2) by ext <;> simp]
    rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have split : (fderiv ℝ D.angle x v,v.2.2) =
      fderiv ℝ D.angle x v • ((1,0) : ℝ × Plane) + (0,v.2.2) := by simp
  dsimp only at he
  rw [ds,split,map_add,map_smul,inner_add_right,real_inner_smul_right,add_div,
    mul_div_assoc,show Y x = (D.angle x,x.2.2) from rfl,he,e,D.form_apply]
  simp only [density,da,formAlong]
  ring

theorem parallel_pullback_interval (hh : IsHarmonic p) (hp : Seed.Fits p)
    {l r : ℝ} (lt : l < r) :
    ∀ᶠ q in 𝓝 (2-cos θ,(0:Plane)), ∀ u ∈ Icc l r,
      let x := (u,q)
      ∀ v : ℝ × ℝ × Plane, D.velocity x *
        (⟪lineField g (D.angle x,x.2.2), fderiv ℝ D.spatial x v⟫ /
          ‖lineField g (D.angle x,x.2.2)‖) =
        D.density x * v.1 +
        (D.velocity x * g.flightWeight x.2 (D.angle x) * fderiv ℝ D.angle x (0,1,0)) * v.2.1 +
        D.form x v.2.2 := by
  let z := (2-cos θ,(0:Plane))
  let Y := fun x : ℝ × ℝ × Plane => (D.angle x,x.2.2)
  have near : ∀ᶠ q in 𝓝 z, ∀ u ∈ Icc l r, DifferentiableAt ℝ D.angle (u,q) ∧
      DifferentiableAt ℝ (linePosition g) (Y (u,q)) ∧ D.angle (u,q) ∈ Ioo (-π) π := by
    apply moving_interval (l := fun _ => l) (r := fun _ => r)
      (P := fun x => DifferentiableAt ℝ D.angle x ∧
        DifferentiableAt ℝ (linePosition g) (Y x) ∧ D.angle x ∈ Ioo (-π) π)
      lt continuousAt_const continuousAt_const
    intro u _
    have ca := D.angle_smooth u 1
    have cy : ContinuousAt Y (u,z) := ca.continuousAt.prodMk_nhds continuousAt_snd.snd
    have cp : ContDiffAt ℝ 1 (linePosition g) (Y (u,z)) := by
      simpa using linePosition_smooth g hh hp (D.angle_inside u) 1
    filter_upwards [ca.eventually (by simp),cy.eventually (cp.eventually (by simp)),
      ca.continuousAt.eventually (isOpen_Ioo.mem_nhds (D.angle_inside u))] with x a b c
    exact ⟨a.differentiableAt (by simp),b.differentiableAt one_ne_zero,c⟩
  have snd : Tendsto Prod.snd (𝓝 z) (𝓝 (0:Plane)) := continuous_snd.continuousAt
  filter_upwards [near,snd.eventually g.solution] with q hq hs u hu x v
  obtain ⟨dt,cp,m⟩ := hq u hu
  obtain ⟨dz,hr,ha⟩ := hs.2 _ (Ioo_subset_Icc_self m)
  exact D.pullback_at x v dt cp (along_field (q := q) cp dz hr
    (lt_trans (by norm_num : (0:ℝ) < 1/2) ha))

theorem parallel_pullback (hh : IsHarmonic p) (hp : Seed.Fits p) :
    ∀ᶠ q in 𝓝 (2-cos θ,(0:Plane)), ∀ u ∈ Icc 0 (2*π),
      let x := (u,q)
      ∀ v : ℝ × ℝ × Plane, D.velocity x *
        (⟪lineField g (D.angle x,x.2.2), fderiv ℝ D.spatial x v⟫ /
          ‖lineField g (D.angle x,x.2.2)‖) =
        D.density x * v.1 +
        (D.velocity x * g.flightWeight x.2 (D.angle x) * fderiv ℝ D.angle x (0,1,0)) * v.2.1 +
        D.form x v.2.2 :=
  D.parallel_pullback_interval hh hp (by positivity)

end PhaseData
end PlasmaLean.Circular.Construction.Flow
