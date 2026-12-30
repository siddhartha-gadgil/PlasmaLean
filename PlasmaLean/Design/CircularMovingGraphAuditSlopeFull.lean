/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditLabelFlow
public import PlasmaLean.Design.CircularMovingGraphAuditLabelInverse

/-! # Equal pressure slopes determine the full differential -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PlasmaLean.Circular.CoilControl Real Set Filter Topology
namespace ReferenceAudit

variable {l L m M ω η b e : ℝ} {H V : ℝ × ℝ → ℝ → ℝ}
    (X : TiltGraph H V l L ω b) (Y : TiltGraph H V l L η e)

/-- The two lifted potentials can differ by a constant. No irrationality
hypothesis on their common straight slope is needed. -/
theorem equal_slope (pl : 0 < l) (pm : 0 < m) (pM : 0 < M)
    (d : TiltGraph.Curvature X Y m M) (same : η = ω) :
    e = b ∧ Y.c = X.c ∧ Y.mom = X.mom ∧ fderiv ℝ Y.F = fderiv ℝ X.F := by
  subst η
  have eq : e = b := by
    have h := (X.quadratic Y pl pm pM d).1
    rw [sub_self,mul_zero] at h
    by_contra ne
    exact (not_lt_of_ge h) (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)))
  subst e
  have u : Y.c = X.c := by
    have h := X.one_side Y pl pm pM d
    simp only [sub_self,zero_pow (by norm_num : 2 ≠ 0),zero_mul,mul_zero,zero_add] at h
    linarith
  obtain ⟨Z,cZ,ax,xa⟩ := straight_labels X pl
  let g := (Y.F-X.F) ∘ TiltGraph.pull Z
  have c : ContDiff ℝ 1 g := (Y.cf.sub X.cf).comp (cZ.prodMk contDiff_snd)
  have bounds (q) :
      m/2*(Y.mom (TiltGraph.pull Z q)-X.mom (TiltGraph.pull Z q))^2 ≤
      -fderiv ℝ g q (ω,1) := by
    have a := (X.pullback Y pl cZ ax q).1
    unfold g
    rw [a,sub_self,neg_zero,zero_sub,neg_neg]
    exact (tilt_convex pm.le (d.diff _) (d.curv _)).1
  obtain ⟨pa,pu,_⟩ := X.pullback_periods Y ax xa
  have nz := no_dissipation (ω:=ω) c
    (fun x y => by simpa only [g,sub_self,mul_zero,add_zero] using pa x y)
    (fun x y => by simpa only [g,u,sub_self,mul_zero,add_zero] using pu x y)
    (fun q => neg_nonneg.mp (le_trans (by positivity) (bounds q)))
  have v : Y.mom = X.mom := by
    funext z
    have j := bounds (X.A z,z.2)
    rw [nz,neg_zero,show TiltGraph.pull Z (X.A z,z.2) = z from Prod.ext (xa z) rfl] at j
    by_contra f
    exact (not_lt_of_ge j) (mul_pos (half_pos pm) (sq_pos_of_ne_zero (sub_ne_zero.mpr f)))
  refine ⟨rfl,u,v,?_⟩
  funext z
  have a : fderiv ℝ Y.F z (1,0) = fderiv ℝ X.F z (1,0) := congrFun v z
  have f : fderiv ℝ Y.F z (0,1) = fderiv ℝ X.F z (0,1) := by rw [X.hj,Y.hj,a]
  apply ContinuousLinearMap.ext
  rintro ⟨x,y⟩
  rw [show (x,y) = x • ((1,0):ℝ × ℝ) + y • ((0,1):ℝ × ℝ) by simp]
  simp only [map_add,map_smul,a,f]

/-- Both alternatives of the change-of-slope lemma. -/
theorem slope_full (pl : 0 < l) (pL : 0 < L) (pm : 0 < m) (pM : 0 < M)
    (k : TiltGraph.Curvature X Y m M) :
    (η - ω = 0 → e - b = 0 ∧ fderiv ℝ Y.F = fderiv ℝ X.F) ∧
    (η - ω ≠ 0 → (e-b)/(η-ω) ∈ Icc (1/(M*L^2)) (1/(m*l^2))) := by
  refine ⟨?_,(slope X Y pl pL pm pM k).2⟩
  intro h
  obtain ⟨a,_,_,g⟩ := equal_slope X Y pl pm pM k (sub_eq_zero.mp h)
  exact ⟨sub_eq_zero.mpr a,g⟩

end ReferenceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
