/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellClose

/-! # Positive parametrization speed on the displaced invariant torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

open scoped RealInnerProductSpace

theorem field_clock {B : Space → Space} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    (tor : FieldTorus B R z ι) (emb : EmbeddedTorus R z)
    (ang : ∀ q : Plane, 0 < angular q.2 (B (torusMap R z q))) :
    ∀ q, ∃ a : ℝ, 0 < a ∧ fderiv ℝ (torusMap R z) q (ι,1) = a • B (torusMap R z q) := by
  rintro ⟨θ,φ⟩
  let p := fun t : ℝ => (θ + t*ι,φ+t)
  let F := torusMap R z
  have p0 : p 0 = (θ,φ) := by simp [p]
  have dp : HasDerivAt p (ι,1) 0 := by
    simpa [p] using (((hasDerivAt_id' (0:ℝ)).mul_const ι).const_add θ).prodMk
      ((hasDerivAt_id' (0:ℝ)).const_add φ)
  obtain ⟨c,hc⟩ := tor.flow θ φ
  have dot := VacuumBoozer.inner_toroidal_of_hasDerivAt
    (ρ := fun t => R (p t).1 (p t).2) (ϕ := fun t => (p t).2)
    (ζ := fun t => z (p t).1 (p t).2) hc dp.snd (tor.R_pos _ _)
  rw [p0,real_inner_smul_right] at dot
  change HasDerivAt (F ∘ p) (c • B (F (θ,φ))) 0 at hc
  have d := ((emb.toPeriodicC2Torus.contDiff_torusMap.differentiable
    (by norm_num)) (p 0)).hasFDerivAt.comp_hasDerivAt 0 dp
  have e := d.unique hc
  rw [p0] at e
  refine ⟨c,?_,e⟩
  have pos := tor.R_pos θ φ
  have a : 0 < ⟪toroidal (cylPoint (R θ φ) φ (z θ φ)),B (F (θ,φ))⟫ := by
    rw [VacuumBoozer.toroidal_cylPoint pos,PiLp.inner_apply,Fin.sum_univ_three]
    simp
    have h := ang (θ,φ)
    change 0 < angular φ (B (F (θ,φ))) at h
    unfold angular at h
    field_simp
    linarith
  exact pos_of_mul_pos_left (lt_of_lt_of_eq one_pos dot.symm) a.le

theorem SweptTorus.clock {V : Set Space} {B : Space → Space} {Z : ℝ → Plane} {ω : ℝ} {k : ℤ}
    (sw : SweptTorus V B Z ω k) (vac : VacuumField V B)
    (tr : ∀ t, Travels V B (2*π) (Z t)) :
    let K := torusMap (sweepR B Z ω k) (sweepZ B Z ω k)
    ∀ q, ∃ a : ℝ, 0 < a ∧ fderiv ℝ K q ((k:ℝ)-ω/(2*π),1) = a • B (K q) := by
  have tor : FieldTorus B (sweepR B Z ω k) (sweepZ B Z ω k) (k-ω/(2*π)) := by
    have ft := sw.2.1 1 one_pos
    rw [one_smul] at ft
    exact ft
  apply field_clock tor sw.2.2.2.2.1
  rintro ⟨x,t⟩
  let Y := suspend (track B) Z (ω/(2*π))
  let y := Y (k*t-x) t
  change 0 < angular t (B (cylPoint (1+y.1) t y.2))
  rw [cyl_position]
  have per : Function.Periodic (fun u => 0 < angular u (B (point (u,y)))) (2*π) := by
    intro u
    simp only [point,position,circle,angular,sin_add_two_pi,cos_add_two_pi]
  change 0 < angular t (B (point (t,y)))
  rw [← per.sub_zsmul_eq (toIcoDiv two_pi_pos 0 t)]
  exact (track_solution vac (tr (k*t-x-turnAngle t*(ω/(2*π)))) _
    (Ioo_subset_Icc_self (turn_open t))).2.2

end PlasmaLean.Circular.Construction.Flow.Persist
