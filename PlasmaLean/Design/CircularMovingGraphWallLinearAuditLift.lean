/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditCompact

/-! # A bounded vector lifting of finite normal expansions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

variable {K : Set Space} {m : Plane → Space}

/-- All constants are uniform in the frequency set and the amplitudes.
The multiplier on the surface can be any fixed smooth periodic vector. -/
theorem vector_lift (i : CurvedFace) (ck : IsClosed K)
    (off : Disjoint K (range i.toTestFace.map))
    (cm : ContDiff ℝ 2 m) (pm : ∀ j, Periodic (fun y => m y j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ),
      ∃ Z : Space → Space, ContDiff ℝ 2 Z ∧ HasCompactSupport Z ∧
        (∀ x ∈ K, Z x = 0) ∧ (∀ q, Z (i.toTestFace.map q) = (facePoly S a q).re • m q) ∧
        motionEnergy Z ≤ C * modeMass S a := by
  obtain ⟨δ,A,pδ,pA,bound⟩ := i.weighted_motion
  obtain ⟨d,pd,hd,ext⟩ := i.compact_tube ck off pδ
  obtain ⟨B,pB,flat⟩ := Frequency.flat_collar (half_pos pd)
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  obtain ⟨L,h⟩ := cp.exists_bound_of_continuousOn
    (cm.continuous.norm.add (cm.continuous_fderiv (by norm_num)).norm).continuousOn
  have u (q : Plane) (hq : q ∈ angularCell) : ‖m q‖ ≤ L ∧ ‖fderiv ℝ m q‖ ≤ L := by
    have t := h q hq
    rw [Pi.add_apply,Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at t
    exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans t,
      (le_add_of_nonneg_left (norm_nonneg _)).trans t⟩
  refine ⟨A*L^2*B,by positivity,?_⟩
  intro S a
  obtain ⟨F,e,c,per,van,ig,b⟩ := flat S a
  let T (p : BoxPoint) := (F p.1 p.2).re • m p.2
  have ct : ContDiff ℝ 2 T :=
    (Complex.reCLM.contDiff.comp (c.of_le (by simp))).smul (cm.comp contDiff_snd)
  have t (j : Fin 3) (r : ℝ) : Periodic (fun q => T (r,q) j) := by
    constructor
    · intro x y
      simp only [T,PiLp.smul_apply,smul_eq_mul,(pm j).first,(per r).1]
    · intro x y
      simp only [T,PiLp.smul_apply,smul_eq_mul,(pm j).second,(per r).2]
  choose f cf _ zf eq supp using fun j => ext _ ((contDiff_piLp 2).mp ct j)
    (t j) (fun r hr q => by simp [T,van r hr])
  let Z (x : Space) : Space := WithLp.toLp 2 (fun j => f j x)
  have cz : ContDiff ℝ 2 Z := (contDiff_piLp 2).mpr cf
  have zero (x) (hx : x ∉ i.tube '' cellBand (d/2)) : Z x = 0 := by
    ext j
    change f j x = 0
    exact image_eq_zero_of_notMem_tsupport (mt (@supp j x) hx)
  have kc : IsCompact (i.tube '' cellBand (d/2)) :=
    (compact_cellBand _).image (i.tube_analytic i.normal_analytic).continuous
  have kz : HasCompactSupport Z := HasCompactSupport.of_support_subset_isCompact kc
    (fun x hx => by_contra fun y => hx (zero x y))
  have iz (r : ℝ) (hr : |r| ≤ d) (q : Plane) : Z (i.tube (r,q)) = T (r,q) := by
    have cl : IsClosed {s | Z (i.tube (s,q)) = T (s,q)} := isClosed_eq
      (cz.continuous.comp ((i.tube_analytic i.normal_analytic).continuous.comp
        (continuous_id.prodMk continuous_const))) (ct.continuous.comp
          (continuous_id.prodMk continuous_const))
    have sub : Ioo (-d) d ⊆ {s | Z (i.tube (s,q)) = T (s,q)} := by
      intro x h
      ext j
      exact eq j x (abs_lt.mpr h) q
    exact (closure_minimal sub cl) (by
      rw [closure_Ioo (by linarith : -d ≠ d)]
      exact abs_le.mp hr)
  refine ⟨Z,cz,kz,fun x hx => ?_,fun q => ?_,?_⟩
  · ext j
    exact zf j x hx
  · simpa [T,e,CurvedFace.tube,CurvedFace.ray] using iz 0 (by simpa using pd.le) q
  refine (bound d pd hd Z (cz.of_le (by norm_num)) zero m (cm.of_le (by norm_num))
    L u F (c.of_le (by simp)) ig iz).trans ?_
  rw [mul_assoc (A*L^2)]
  exact mul_le_mul_of_nonneg_left b (by positivity)

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
