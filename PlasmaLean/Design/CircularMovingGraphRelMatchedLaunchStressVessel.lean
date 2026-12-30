/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedLaunchStressCore
public import PlasmaLean.Design.CircularMovingGraphRelMatchedLaunchStressBalance

/-! # The closed particle support stays inside the wall -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel Average InnerProductSpace
open Fields.QSRank Vacuum RelBackground
open Mild.Pulse.Spatial
open PhaseData Forms Contract PolynomialField Design.RationalStellarator
namespace LaunchStress
open Mollifier Mollifier.Residual
variable {τ β : ℝ} {v : Device τ β} {r w L M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
variable {P : Profiles J} {x : Space}
variable {a : Preparation} {c N : ℝ} {z : Zone a c N} {q Rₘ C K D : ℝ}

theorem expand_layer {A : Set Space} (l : 0 < L) :
    thickening w (expand L A) = expand L (thickening (w/L) A) := by
  ext z
  change z ∈ thickening w (expand L A) ↔ L⁻¹ • z ∈ thickening (w/L) A
  rw [mem_thickening_iff,mem_thickening_iff]
  constructor
  · rintro ⟨y,b,d⟩
    exact ⟨L⁻¹ • y,b,by rw [dist_shrink l]; exact div_lt_div_of_pos_right d l⟩
  rintro ⟨y,b,d⟩
  refine ⟨L • y,(expand_mem l).mpr b,?_⟩
  have j := dist_shrink l z (L • y)
  rw [inv_smul_smul₀ l.ne'] at j
  exact (div_lt_div_iff_of_pos_right l).mp (j ▸ d)

theorem gas_contained (h : Tubes P (w/L)) (l : 0 < L) :
    closure (gas v w L) ⊆ expand L v.W := by
  rw [gas,expand_layer l,expand_closure l]
  apply preimage_mono
  refine (closure_minimal ?_ isClosed_cthickening).trans h.wall
  intro y m
  obtain ⟨z,q,d⟩ := mem_thickening_iff.mp m
  exact thickening_subset_cthickening _ _ (mem_thickening_iff.mpr
    ⟨z,subset_closure q,d.trans (by linarith [h.positive])⟩)

theorem vessel_magnetic (p : 0 < w) (l : 0 < L) (i : x ∈ expand L (closure v.W)) :
    ContDiffAt ℝ 1 (magnetic v w L) x ∧ fieldDiv (magnetic v w L) x = 0 ∧
    fieldCurl (magnetic v w L) x = fieldCurl (Traces.physical v w L) x := by
  obtain ⟨m,n,e⟩ := vessel_field (v:=v) (x:=L⁻¹ • x) (div_pos p l) i
  have f : magnetic v w L = Residual.field v (w/L) ∘ Dilation.back L := rfl
  rw [f]
  refine ⟨m.comp x (by change ContDiffAt ℝ 1 (fun y : Space => L⁻¹ • y) x; fun_prop),?_,?_⟩
  · change fieldDiv (fun y => Residual.field v (w/L) (L⁻¹ • y)) x = _
    have g (F : Space → Space) : fieldDiv (fun y => F (L⁻¹ • y)) x =
        L⁻¹ * fieldDiv F (L⁻¹ • x) := by
      rw [fieldDiv,fderiv_comp_smul]
      simp [fieldDiv,divOp,Finset.mul_sum]
    rw [g,n,mul_zero]
  rw [Traces.physical,scaled_curl,scaled_curl,Dilation.back,e]

theorem pressure_lower (J : Gaps u) (p : 0 < w) (l : 0 < L) (x : Space) :
    28.8 * fraction w (expand L (outsideRegion v)) x ≤ J.pressure (w/L) (L⁻¹ • x) := by
  obtain ⟨K,_,a⟩ := J.first.uniform
  obtain ⟨D,_,b⟩ := J.last.uniform
  have h := (trial_bound (a:=32) (b:=28.8) v.v.dom.nested
    (a _ (le_max_left K D)) (b _ (le_max_right K D)) (div_pos p l) (L⁻¹ • x)).1
  have t := fraction_expand l (w/L) v.v.dom.oo.measurableSet x
  rw [mul_div_cancel₀ _ l.ne'] at t
  rw [t]
  rw [min_eq_right (by norm_num : (28.8:ℝ) ≤ 32)] at h
  exact h

theorem trace_lower (d : SpatialLaunch z q Rₘ C K (gas v w L) (J.state w L S))
    (p : 0 < w) (l : 0 < L) (s : Correction J (w/L) M S)
    (m : 0 < M) (j : M * (w/L) ≤ 1/2) (x : Space) :
    43.2 * fraction w (expand L (outsideRegion v)) x ≤
      particleTrace (fun y => launch z q (J.state w L S) (x,y)) := by
  have h := (physical_anisotropy d p l s m j x).1
  linarith only [h,pressure_lower J p l x]

theorem trace_in_gas (d : SpatialLaunch z q Rₘ C K (gas v w L) (J.state w L S))
    (e : x ∉ gas v w L) :
    particleTrace (fun y => launch z q (J.state w L S) (x,y)) = 0 := by
  have h (y : PhasePoint) : launch z q (J.state w L S) (x,y) = 0 :=
    Classical.byContradiction fun t => e (d.support _ t).1
  simp [particleTrace,particleRow,h]

end LaunchStress

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
