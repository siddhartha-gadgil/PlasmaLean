/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallVacuum
public import PlasmaLean.Design.CircularMovingGraphWallWeightBase
public import PlasmaLean.Design.CircularMovingEnergyGradientMollify
public import PlasmaLean.Design.CircularMovingGraphEulerian
public import PlasmaLean.Design.CircularMovingDoubleExtension

/-! # Weighted minimization and linear response in a fixed conducting wall -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace


namespace WallVacuum

variable {D Ω : Set Space} {B V : Space → Space}

theorem gradient_visible (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (op : IsOpen Ω) (sub : closure D ⊆ Ω) {f : Space → ℝ}
    (cf : ContDiffOn ℝ 1 f Ω) {v : ShellL2 D}
    (ev : ⇑v =ᵐ[volume.restrict D] gradient f) : v ∈ (invisibleSpace D)ᗮ := by
  obtain ⟨g,cg,kg,same⟩ := cut_regular cp op sub (by norm_num) cf
  intro z hz
  have zero := (mem_iff cp z).mp hz
  have test (φ : Space → ℝ) (c : ContDiff ℝ 2 φ) (_ : HasCompactSupport φ) :
      (∫ x in D, fderiv ℝ φ x (z x)) = 0 := by
    have t : ClosedTest (closure D) (gradient φ) :=
      ⟨univ,isOpen_univ,subset_univ _,(gradient_test c).1.contDiffOn,
        fun x _ => (gradient_test c).2 x⟩
    simpa only [inner_gradient_right,star_trivial,starRingEnd_apply] using zero _ t
  rw [L2.inner_def]
  refine Eq.trans ?_ (compact_test_one test cg kg)
  apply integral_congr_ae
  filter_upwards [ev,ae_restrict_mem md] with x hx h
  rw [hx,inner_gradient_right,(same x (subset_closure h)).fderiv_eq]
  simp

theorem eulerian_rate (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (op : IsOpen Ω) (sub : closure D ⊆ Ω)
    (cb : ContDiffOn ℝ 1 B Ω) (cv : ContDiff ℝ 1 V)
    (curl : ∀ x ∈ D, fieldCurl B x = 0) (div : ∀ x ∈ D, fieldDiv B x = 0)
    (b : MemLp B 2 (volume.restrict D)) (q : MemLp (frozen V B) 2 (volume.restrict D))
    {W : ℝ → ShellL2 D →L[ℝ] ShellL2 D} {A : ShellL2 D →L[ℝ] ShellL2 D}
    (d : HasDerivAt W A 0) (e : W 0 = ContinuousLinearMap.id ℝ _)
    (rate : ⇑(A (b.toLp B)) =ᵐ[volume.restrict D] fun x => -firstVariation V x (B x)) :
    HasDerivAt (fun t => Weighted.solution (invisibleSpace D) (W t) (b.toLp B) +
      t • q.toLp (frozen V B)) (project D (q.toLp (frozen V B))) 0 := by
  let u := q.toLp (frozen V B)
  let a := A (b.toLp B)
  have vis : a - u ∈ (invisibleSpace D)ᗮ := by
    apply gradient_visible cp md op sub (cb.inner ℝ cv.contDiffOn)
    have eq : (fun y => cross (B y) (V y)) = -fun y => cross (V y) (B y) := by
      funext y
      ext k
      fin_cases k <;> simp [cross,crossProduct] <;> ring
    filter_upwards [Lp.coeFn_sub a u,rate,q.coeFn_toLp,ae_restrict_mem md] with x h hx hu m
    have base := eulerian_curl ((cb.contDiffAt (op.mem_nhds (sub (subset_closure m)))).differentiableAt
      one_ne_zero) (cv.differentiable one_ne_zero x) (curl x m) (div x m)
    have neg : fieldCurl (fun y => cross (B y) (V y)) x = -frozen V B x := by
      rw [eq,fieldCurl,fderiv_neg,frozen,fieldCurl,Forms.curlOp_eq_curl,Forms.curlOp_eq_curl]
      exact map_neg curlCLM _
    rw [neg] at base
    rw [h]
    change a x - u x = _
    rw [show a x = _ from hx,show u x = _ from hu]
    exact by rw [← neg_eq_iff_eq_neg.mpr base]; abel
  have z := (invisibleSpace D).starProjection_apply_eq_zero_iff.mpr vis
  rw [map_sub,sub_eq_zero] at z
  have r := (Weighted.rate (invisibleSpace D) (b.toLp B) d e).add
    ((hasDerivAt_id' (0:ℝ)).smul_const u)
  change HasDerivAt _ (u - (invisibleSpace D).starProjection u) _
  rw [← z,sub_eq_neg_add]
  simpa only [one_smul] using! r

end WallVacuum

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
