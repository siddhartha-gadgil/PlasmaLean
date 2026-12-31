/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNewtonGeometry
public import PlasmaLean.Design.CircularMovingGraphAuditNewtonSlope

/-! # Uniform strip and twist constants for the moving frame -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open RotationSeries

namespace NewtonAudit
variable {P : Angles → Angles} {ρ : Angles → ℂ} {X X₀ : ℂ → Angles}
  {Ω b b₀ σ m c e d : ℝ}

def shearBound (m c : ℝ) := (frameBound m)^4/c + c*m
def scale (m c : ℝ) := 2*(frameBound m)^4/c

theorem frame_pos (pm : 1 ≤ m) : 0 < frameBound m := by
  unfold frameBound
  positivity

theorem shear_pos (pm : 1 ≤ m) (pc : 0 < c) : 0 < shearBound m c := by
  have := frame_pos pm
  unfold shearBound
  positivity

theorem shear {q : Angles → ℂ} {M : ℝ}
    (a : Geometry P X q Ω b M) (z : ℂ) (hz : |z.im| < b) :
    ‖torsion P X q Ω z‖ ≤ M^4 := by
  have pm := a.one
  have t : ‖transverse (deriv X z) (q (X z))‖ ≤ M*M := by
    rw [transverse,Prod.norm_def]
    apply max_le
    · rw [norm_zero]; positivity
    rw [div_eq_mul_inv,norm_mul]
    exact mul_le_mul (a.density z hz) (a.angleInv z hz) (norm_nonneg _) (by linarith)
  rw [torsion,div_eq_mul_inv,norm_mul]
  have top := ((norm_fst_le _).trans ((RotationSeries.jac P X z).le_opNorm _)).trans
    (mul_le_mul (a.derivative z hz) t (norm_nonneg _) (by linarith))
  refine (mul_le_mul top (a.angleInv (z+Ω) (by simpa)) (norm_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem SmallTwist.torsion_bound {s : ℝ}
    (a : Geometry P X (recArea ρ) Ω b (frameBound m))
    (u : SmallTwist P X b σ m s) (ps : 0 < s) (pm : 1 ≤ m) (z : ℂ) (hz : |z.im| < b) :
    ‖torsion P X (recArea ρ) Ω z‖ ≤ s*(frameBound m)^4 := by
  have h := frame_pos pm
  have sub : m ≤ frameBound m := by unfold frameBound; linarith [pow_pos (show 0 < m by linarith) 3]
  rw [torsion_eq,twist,div_eq_mul_inv,mul_inv,mul_inv,norm_mul,norm_mul,norm_mul]
  refine (mul_le_mul ((u.shear z hz).trans (mul_le_mul_of_nonneg_left sub ps.le))
    (mul_le_mul (mul_le_mul (a.density z hz) (a.angleInv z hz) (norm_nonneg _) h.le)
      (a.angleInv (z+Ω) (by simpa)) (norm_nonneg _) (by positivity))
    (by positivity) (by positivity)).trans (le_of_eq (by ring))

theorem Data.scaled_step {s : ℝ} (u : Data P ρ X₀ Ω b₀ σ m s) (x : Curve X b)
    (st : SmallTwist P X b σ m s) (hs : 0 < s)
    (pm : 1 ≤ m) (pc : 0 < c) (ps : 0 < σ) (unit : σ ≤ 1)
    (pb : 0 < b) (r : b ≤ b₀) (h : Near X X₀ b (2*σ)) (sm : s*e < σ)
    (err : ∀ z : ℂ, |z.im| < b → ‖P (X z) - X (z+Ω)‖ ≤ s*e) :
    StepData P X (recArea ρ) Ω b (frameBound m) (shearBound m c) (s*c)
      (scale m c * e) (m/c) (σ/2) := by
  have pm' : 0 < m := by linarith
  have pf := frame_pos pm
  have pk := shear_pos pm pc
  have a := u.tube X b pb r x h
  have g := a.geometry x pm ps (fun _ => u.tangent_bound unit r h)
    (fun z hz => (err z hz).trans_lt sm)
  refine ⟨g,⟨x.degree,u.ret,fun y => by rw [recArea,recArea,u.density y]⟩,pk,
    by positivity,by positivity,?_,?_,?_,?_,?_⟩
  · intro z hz
    have d := a.patch z hz _ (Metric.mem_ball_self ps)
    exact d.dr.inv d.nz
  · intro z hz y hy
    have h' := a.patch z hz y (Metric.closedBall_subset_ball (by linarith : σ/2 < σ) hy)
    have v := st.second z hz y (Metric.closedBall_subset_ball (by linarith : σ/2 < σ) hy)
    exact ⟨h'.dp,h'.ddp,v.trans (le_of_eq (by field_simp))⟩
  · intro z hz
    apply (st.torsion_bound g hs pm z hz).trans
    rw [mul_assoc s c,shearBound,mul_add,mul_div_cancel₀ _ pc.ne']
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hs.le
  · rw [torsion_eq]
    apply le_trans _ a.mean
    rw [div_le_div_iff₀ pk pm',mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hs.le
  intro z hz
  apply (err z hz).trans
  unfold scale
  field_simp
  exact le_rfl

theorem Data.step (u : Data P ρ X₀ Ω b₀ σ m) (x : Curve X b)
    (pm : 1 ≤ m) (pc : 0 < c) (ps : 0 < σ) (unit : σ ≤ 1)
    (pb : 0 < b) (r : b ≤ b₀) (h : Near X X₀ b (2*σ)) (sm : e < σ)
    (err : ∀ z : ℂ, |z.im| < b → ‖P (X z) - X (z+Ω)‖ ≤ e) :
    StepData P X (recArea ρ) Ω b (frameBound m) (shearBound m c) c
      (scale m c * e) (m/c) (σ/2) := by
  have one := unit_twist ps (u.tube X b pb r x h).patch
  simpa only [one_mul] using
    u.scaled_step x one zero_lt_one pm pc ps unit pb r h (e := e)
      (by simpa only [one_mul]) (fun z hz => by simpa only [one_mul] using err z hz)

end NewtonAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
