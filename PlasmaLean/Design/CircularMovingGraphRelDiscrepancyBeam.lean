/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyMaxwell
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyWave

/-! # Backward spherical wave tests on a compact cylinder -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Maxwell

variable {t R L : ℝ} {a : Space} {D : Set Space}
    {X Y J G : Spacetime → Space} {ρ : Spacetime → ℝ}
    {A B U V : Space → Space} {φ : ℝ × Space → ℝ} {k : Space → ℝ}

def foot (t : ℝ) (w : Space) (y : ℝ × Space) := y.2 - (t-y.1) • w

def beam (t : ℝ) (w : Space) (k : Space → ℝ) (v : Space) (y : ℝ × Space) :=
  (t-y.1) * along k v (foot t w y)

def lead (t : ℝ) (w : Space) (k : Space → ℝ) (y : ℝ × Space) :=
  k (foot t w y) - beam t w k w y

theorem foot_smooth (t : ℝ) (w : Space) : ContDiff ℝ ∞ (foot t w) := by
  unfold foot
  fun_prop

theorem beam_smooth (h : ContDiff ℝ ∞ k) (t : ℝ) (w v : Space) :
    ContDiff ℝ ∞ (beam t w k v) :=
  (contDiff_const.sub contDiff_fst).mul ((along_smooth h v).comp (foot_smooth t w))

theorem outside (b : closedBall a (R+t) ⊆ D) (s : tsupport k ⊆ ball a R)
    (w : Ray) {u : ℝ} (j : u ∈ Icc 0 t) {x : Space} (d : x ∉ D) :
    ∀ᶠ y in 𝓝 (u,x), foot t w y ∉ tsupport k := by
  refine ((foot_smooth t w).continuous.tendsto (u,x)).eventually
    (p:=fun z => z ∉ tsupport k) ((isClosed_tsupport k).isOpen_compl.eventually_mem ?_)
  intro i
  apply d
  apply b
  apply mem_closedBall.mpr
  have m := mem_ball.mp (s i)
  have n := dist_triangle x (foot t w (u,x)) a
  have p : dist x (foot t w (u,x)) = t-u := by
    rw [foot,dist_eq_norm]
    simp [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr j.2),
      mem_sphere_zero_iff_norm.mp w.property]
  linarith [j.1]

theorem beam_test (h : ContDiff ℝ ∞ k) (b : closedBall a (R+t) ⊆ D)
    (s : tsupport k ⊆ ball a R) (w : Ray) (v : Space) : Compact t D (beam t w k v) := by
  refine ⟨beam_smooth h t w v,fun u j x d => notMem_tsupport_iff_eventuallyEq.mpr ?_⟩
  filter_upwards [outside b s w j d] with y l
  simp [beam,along,fderiv_of_notMem_tsupport ℝ l]

theorem lead_test (h : ContDiff ℝ ∞ k) (b : closedBall a (R+t) ⊆ D)
    (s : tsupport k ⊆ ball a R) (w : Ray) : Compact t D (lead t w k) := by
  refine ⟨(h.comp (foot_smooth t w)).sub (beam_smooth h t w w),
    fun u j x d => notMem_tsupport_iff_eventuallyEq.mpr ?_⟩
  filter_upwards [outside b s w j d] with y l
  simp [lead,beam,along,fderiv_of_notMem_tsupport ℝ l,image_eq_zero_of_notMem_tsupport l]

theorem beam_deriv (h : ContDiff ℝ ∞ k) (t : ℝ) (w v : Space)
    (y : ℝ × Space) (b : ℝ) (z : Space) :
    fderiv ℝ (beam t w k v) y (b,z) =
      b * (-fderiv ℝ k (foot t w y) v + (t-y.1) * fderiv ℝ (fderiv ℝ k) (foot t w y) w v)
      + (t-y.1) * fderiv ℝ (fderiv ℝ k) (foot t w y) z v := by
  have r := ((ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt (x:=y)).const_sub t
  have d := (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt.sub (r.smul_const w)
  have l := r.mul ((((along_smooth h v).differentiable (by simp)) _).hasFDerivAt.comp y d)
  rw [show fderiv ℝ (beam t w k v) y = _ from l.fderiv]
  simp [second k h,foot,along]
  ring

theorem lead_deriv (h : ContDiff ℝ ∞ k) (t : ℝ) (w : Space)
    (y : ℝ × Space) (b : ℝ) (z : Space) :
    fderiv ℝ (lead t w k) y (b,z) =
      b * (2 * fderiv ℝ k (foot t w y) w - (t-y.1) * fderiv ℝ (fderiv ℝ k) (foot t w y) w w)
      + fderiv ℝ k (foot t w y) z - (t-y.1) * fderiv ℝ (fderiv ℝ k) (foot t w y) z w := by
  have r := ((ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt (x:=y)).const_sub t
  have d := (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt.sub (r.smul_const w)
  have l := (((h.differentiable (by simp)) _).hasFDerivAt.comp y d).sub
    (((beam_smooth h t w w).differentiable (by simp) y).hasFDerivAt)
  rw [show fderiv ℝ (lead t w k) y = _ from l.fderiv,
    show ∀ l m : ℝ × Space →L[ℝ] ℝ, (l-m) (b,z) = l (b,z) - m (b,z) from fun _ _ => rfl,beam_deriv h]
  simp [foot]
  ring

end Maxwell

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
