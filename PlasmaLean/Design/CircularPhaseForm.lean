/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPhaseDensity

/-! # Label coefficients of the parallel velocity one-form -/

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

/-- Cartesian position on a field line with launch labels y.2 at angle y.1. -/
def linePosition (g : Flow p π) (y : ℝ × Plane) : Euclid3 :=
  position y.1 (g.u y.2 y.1).1 (g.u y.2 y.1).2

def lineField (g : Flow p π) (y : ℝ × Plane) : Euclid3 :=
  field p (y.1,g.u y.2 y.1)

/-- The component along a launch direction a, holding phase and energy fixed.
The two terms use angle motion and label motion at fixed angle, respectively. -/
def formAlong (a : Plane) (x : ℝ × ℝ × Plane) : ℝ :=
  let y := (D.angle x,x.2.2)
  D.velocity x * (g.flightWeight x.2 y.1 * fderiv ℝ D.angle x (0,0,a) +
    ⟪lineField g y, fderiv ℝ (linePosition g) y (0,a)⟫ / ‖lineField g y‖)

def form (x : ℝ × ℝ × Plane) : Plane →L[ℝ] ℝ :=
  D.formAlong (1,0) x • ContinuousLinearMap.fst ℝ ℝ ℝ +
    D.formAlong (0,1) x • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem form_apply (x : ℝ × ℝ × Plane) (a : Plane) :
    D.form x a = D.formAlong a x := by
  have e : ((0,0,a) : ℝ × ℝ × Plane) =
      a.1 • ((0,0,(1,0)) : ℝ × ℝ × Plane) + a.2 • ((0,0,(0,1)) : ℝ × ℝ × Plane) := by
    ext <;> simp
  have f : ((0,a) : ℝ × Plane) =
      a.1 • ((0,(1,0)) : ℝ × Plane) + a.2 • ((0,(0,1)) : ℝ × Plane) := by
    ext <;> simp
  change D.formAlong (1,0) x * a.1 + D.formAlong (0,1) x * a.2 = _
  simp only [formAlong]
  rw [e,f,map_add,map_smul,map_smul,map_add,map_smul,map_smul,
    inner_add_right,real_inner_smul_right,real_inner_smul_right,smul_eq_mul,smul_eq_mul]
  ring

theorem velocity_smooth (u : ℝ) (n : ℕ) :
    ContDiffAt ℝ n D.velocity (u,2-cos θ,0) := by
  let z : ℝ × Plane := (2-cos θ,0)
  let T := fun x : ℝ × ℝ × Plane => (D.angle x,x.2)
  have cT : ContDiffAt ℝ n T (u,z) := (D.angle_smooth u n).prodMk contDiffAt_snd
  have L : ContDiffAt ℝ n (fun x : ℝ × ℝ × Plane => D.l x.2) (u,z) :=
    (D.cl n).comp (f := Prod.snd) (u,z) contDiffAt_snd
  have R : ContDiffAt ℝ n (fun x : ℝ × ℝ × Plane => D.r x.2) (u,z) :=
    (D.cr n).comp (f := Prod.snd) (u,z) contDiffAt_snd
  have c : ContDiffAt ℝ n (fun x : ℝ × ℝ × Plane =>
      (D.r x.2-D.l x.2)/2 * sin x.1) (u,z) := by fun_prop
  have mem := D.angle_mem u
  have p : 0 < D.G (T (u,z)) := by
    have b := D.near.self_of_nhds.2.2.2.2.2.2.1
    exact b (D.angle (u,z)) (by rw [D.left,D.right]; exact mem)
  have cg : ContDiffAt ℝ n (fun x => 2 * D.G (T x)) (u,z) :=
    contDiffAt_const.mul ((D.cg _ mem n).comp (u,z) (f := T) cT)
  exact c.mul (cg.sqrt (mul_pos (by norm_num) p).ne')

theorem formAlong_smooth (hh : IsHarmonic p) (hp : Seed.Fits p)
    (a : Plane) (u : ℝ) (n : ℕ) :
    ContDiffAt ℝ n (D.formAlong a) (u,2-cos θ,0) := by
  let x := (u,2-cos θ,(0:Plane))
  let Y := fun v : ℝ × ℝ × Plane => (D.angle v,v.2.2)
  let t := D.angle x
  have h := D.near.self_of_nhds
  have ht : t ∈ Ioo (-π) π := by
    have b : t ∈ Icc (D.l x.2) (D.r x.2) := phase_mem (h.2.1.trans h.2.2.1) u
    exact ⟨h.1.trans_le b.1,b.2.trans_lt h.2.2.2.1⟩
  have cy : ContDiffAt ℝ n Y x := (D.angle_smooth u n).prodMk contDiffAt_snd.snd
  have cp : ContDiffAt ℝ (↑(n+1 : ℕ)) (linePosition g) (t,0) := by
    have cj := g.joint_smooth hh hp ht (n+1)
    unfold linePosition position circle
    fun_prop
  have cb : ContDiffAt ℝ n (lineField g) (t,0) := by
    have cf : ContDiffAt ℝ n (field p) (t,g.u 0 t) := by
      rw [g.zero t (Ioo_subset_Icc_self ht)]
      exact field_axis_regular p t n
    exact cf.comp (f := fun y : ℝ × Plane => (y.1,g.u y.2 y.1)) (t,0)
      (contDiffAt_fst.prodMk (g.joint_smooth hh hp ht n))
  have nz : lineField g (Y x) ≠ 0 := by
    change field p (t,g.u 0 t) ≠ 0
    rw [g.zero t (Ioo_subset_Icc_self ht)]
    apply norm_pos_iff.mp
    have b := (g.base hp 0 0 t (Ioo_subset_Icc_self ht)).1
    simp only [strength,ray,Prod.mk_zero_zero,smul_zero,g.zero t (Ioo_subset_Icc_self ht)] at b
    rw [b]
    linarith [Real.cos_le_one t]
  have B : ContDiffAt ℝ n (lineField g ∘ Y) x := cb.comp x (f := Y) cy
  have P : ContDiffAt ℝ n (fun v => fderiv ℝ (linePosition g) (Y v) (0,a)) x :=
    ((cp.fderiv_right (by simp : (n : WithTop ℕ∞) + 1 ≤ ↑(n+1:ℕ))).comp
      x (f := Y) cy).clm_apply contDiffAt_const
  have T : ContDiffAt ℝ n (fun v => fderiv ℝ D.angle v (0,0,a)) x :=
    ((D.angle_smooth u (n+1)).fderiv_right (by simp)).clm_apply contDiffAt_const
  have W : ContDiffAt ℝ n (fun v : ℝ × ℝ × Plane => g.flightWeight v.2 (D.angle v)) x :=
    (D.cw _ (D.angle_mem u) n).comp x (f := fun v => (D.angle v,v.2))
      ((D.angle_smooth u n).prodMk contDiffAt_snd)
  exact (D.velocity_smooth u n).mul ((W.mul T).add
    ((B.inner ℝ P).div (B.norm ℝ nz) (norm_ne_zero_iff.mpr nz)))

theorem form_smooth (hh : IsHarmonic p) (hp : Seed.Fits p) (u : ℝ) (n : ℕ) :
    ContDiffAt ℝ n D.form (u,2-cos θ,0) :=
  ((D.formAlong_smooth hh hp (1,0) u n).smul contDiffAt_const).add
    ((D.formAlong_smooth hh hp (0,1) u n).smul contDiffAt_const)

theorem form_periodic :
    ∀ᶠ x in 𝓝 (2-cos θ,(0:Plane)), D.form (0,x) = D.form (2*π,x) := by
  filter_upwards with x
  simp [form,formAlong,velocity,phaseVelocity]

end PhaseData
end PlasmaLean.Circular.Construction.Flow
