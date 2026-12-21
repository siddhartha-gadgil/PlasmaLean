/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRigidArcs
public import PlasmaLean.Design.CircularPersistSpeed
public import PlasmaLean.Design.CircularGermTorus

/-! # Positive angular speed on a selected section orbit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem angular_positive (h : IrrationalTorus p R z ι) (q : Plane) :
    0 < angular q.2 (target p (torusMap R z q)) := by
  let K := torusMap R z
  obtain ⟨_,tor,_,_,_,_,_,ck,_,_,_,_,_,_,_,dk⟩ := h
  obtain ⟨a,pa,e,_⟩ := dk q
  have pos := (tor 1 one_pos).R_pos q.1 q.2
  let v : Plane := (ι,1)
  have dot : ⟪toroidal (K q), fderiv ℝ K q v⟫ = (1:ℝ) := by
    let r : ℝ → ℝ × ℝ := fun t => q + t • v
    have r0 : r 0 = q := by simp [r]
    have dr : HasDerivAt r v 0 := by
      simpa [r] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add q)
    have dg := (ck.differentiable (by norm_num) q).hasFDerivAt
    have dk' : HasFDerivAt K (fderiv ℝ K q) (r 0) := r0.symm ▸ dg
    have d := VacuumBoozer.inner_toroidal_of_hasDerivAt
      (ρ := fun t => R (r t).1 (r t).2) (ϕ := fun t => (r t).2)
      (ζ := fun t => z (r t).1 (r t).2)
      (dk'.comp_hasDerivAt 0 dr) dr.snd ((tor 1 one_pos).R_pos _ _)
    rw [r0] at d
    exact d
  unfold K v at dot
  rw [e,real_inner_smul_right] at dot
  have w : 0 < ⟪toroidal (torusMap R z q), target p (torusMap R z q)⟫ :=
    pos_of_mul_pos_right (by rw [dot]; exact one_pos) pa.le
  rw [show torusMap R z q = cylPoint (R q.1 q.2) q.2 (z q.1 q.2) from rfl,
    VacuumBoozer.toroidal_cylPoint pos, PiLp.inner_apply, Fin.sum_univ_three] at w
  simp at w
  unfold angular torusMap
  field_simp at w
  linarith

theorem orbit (d : SectionWitness F R z ι) (h : IrrationalTorus p R z ι)
    (inside : ∀ x, d.Z x ∈ F.LaunchDomain) (x : ℝ) :
    ∀ t ∈ Icc (-(2*π)) (2*π), point (t,F.u (d.Z x) t) ∈ range (torusMap R z) ∧
      0 < angular t (target p (point (t,F.u (d.Z x) t))) := by
  let q := fun t : ℝ => (d.k*t-(x+t*(d.Ω/(2*π))),t)
  let f := fun t => point (t,F.u (d.Z x) t)
  have eq : EqOn (torusMap R z ∘ q) f (Ioo (-(2*π)) (2*π)) := by
    intro t ht
    change cylPoint (R (q t).1 t) t (z (q t).1 t) = _
    simp only [d.radial,d.height]
    simp only [q,sub_sub_cancel, d.turn.chart _ _ ht,add_sub_cancel_right]
    exact cyl_position _ _
  have cl : closure (Ioo (-(2*π)) (2*π)) = Icc (-(2*π)) (2*π) :=
    closure_Ioo (by linarith [two_pi_pos] : -(2*π) ≠ 2*π)
  have cu : ContinuousOn (F.u (d.Z x)) (Icc (-(2*π)) (2*π)) := fun t ht =>
    ((interior_subset (inside x)).2 t ht).1.continuousAt.continuousWithinAt
  have cf : ContinuousOn f (Icc (-(2*π)) (2*π)) :=
    point_smooth.continuous.comp_continuousOn (continuousOn_id.prodMk cu)
  have c : Continuous (torusMap R z ∘ q) :=
    h.2.2.2.2.1.periodicTorus.continuous_torusMap.comp (by unfold q; fun_prop)
  have full : EqOn (torusMap R z ∘ q) f (closure (Ioo (-(2*π)) (2*π))) :=
    by
      intro t ht
      have ht' : t ∈ Icc (-(2*π)) (2*π) := cl ▸ ht
      have : NeBot (𝓝[Ioo (-(2*π)) (2*π)] t) := mem_closure_iff_nhdsWithin_neBot.mp ht
      exact tendsto_nhds_unique_of_eventuallyEq c.continuousAt.continuousWithinAt
        ((cf t ht').mono Ioo_subset_Icc_self)
        (eventually_mem_nhdsWithin.mono (fun _ hy => eq hy))
  rw [cl] at full
  intro t ht
  have e : torusMap R z (q t) = point (t,F.u (d.Z x) t) := full ht
  exact ⟨⟨q t,e⟩, e ▸ angular_positive h (q t)⟩

end PlasmaLean.Circular.Construction.Flow.Persist
