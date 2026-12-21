/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPhaseRamp

/-! # Testing a critical set by a competing closed form -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space} {F G : ℝ × ℝ → ℝ}
variable {c C D r ε : ℝ} {q : ℝ × ℝ}

variable {m l : ℝ} {S : Set (ℝ × ℝ)}


variable {K B X : ℝ × ℝ → Space} {t : ℝ}

private theorem safe_gradient (df : Differentiable ℝ G)
    (bound : ∀ᶠ z in 𝓝 q, ∀ v, fderiv ℝ G z v ≤ ‖A z v‖) : SafeAt A G q := by
  obtain ⟨r,pr,sub⟩ := Metric.mem_nhds_iff.mp bound
  refine ⟨_,Metric.ball_mem_nhds q pr,?_⟩
  intro x hx y hy M major
  let γ := fun s : ℝ => x + s • (y-x)
  have d (s : ℝ) : HasDerivAt (G ∘ γ) (fderiv ℝ G (γ s) (y-x)) s := by
    apply (df (γ s)).hasFDerivAt.comp_hasDerivAt
    simpa [γ] using (((hasDerivAt_id' s).smul_const (y-x)).const_add x)
  have c : Continuous (G ∘ γ) := continuous_iff_continuousAt.mpr fun s => (d s).continuousAt
  obtain ⟨s,hs,eq⟩ := exists_hasDerivAt_eq_slope (G ∘ γ)
    (fun s => fderiv ℝ G (γ s) (y-x)) zero_lt_one c.continuousOn (fun s _ => d s)
  have mem : γ s ∈ segment ℝ x y := by
    rw [segment_eq_image']
    exact ⟨s,Ioo_subset_Icc_self hs,rfl⟩
  have b := (sub ((convex_ball q r).segment_subset hx hy mem) (y-x)).trans (major _ mem)
  rw [eq] at b
  simpa [γ] using b

theorem TraceForm.anchor_test (x : TraceForm K X 1 l)
    (px : ∀ x u, A (x+2*π,u) = A (x,u)) (pt : ∀ x u, A (x,u+2*π) = A (x,u))
    (best : IsGreatest {a | Allowed A a} m) (metric : A = pressureMetric K B t)
    (cl : IsClosed S) (sx : ∀ x u, (x+2*π,u) ∈ S ↔ (x,u) ∈ S)
    (st : ∀ x u, (x,u+2*π) ∈ S ↔ (x,u) ∈ S)
    (bd : ∀ q ∉ S, ‖X q‖^2 ≤ ‖B q‖^2+2*t) (ml : m < l) :
    ∃ q ∈ S, CriticalAnchor A m q := by
  obtain ⟨_,_,_,_,G,cg,gx,gt,d⟩ := x
  have df := cg.differentiable (by norm_num)
  obtain ⟨E,pe,le,_⟩ := seed_taylor (by simpa using cg : ContDiff ℝ 2 G) gx gt
  have lg : LipschitzWith ⟨E,pe.le⟩ G := LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.dist_eq,dist_eq_norm]
    exact le a b
  apply anchor_trial px pt best cl sx st _ lg gx gt ml
  intro q out
  apply safe_gradient df
  filter_upwards [cl.isOpen_compl.mem_nhds out] with z hz
  intro v
  rw [← d,metric,pressureMetric,smul_apply,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _)]
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (bd z hz)) (norm_nonneg _))

end PlasmaLean.Circular.Construction.Flow
