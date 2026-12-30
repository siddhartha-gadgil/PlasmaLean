/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditHalfBalance

/-! # Normal derivative tests localized to the chosen open collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.HalfAudit
open WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {f w r s : Label} {U V : Plane → Plane} {E M : ℝ}

variable {i : CurvedFace} {N Ω : Set Space} {σ : ℝ}
    {X : Map3} {Q : Space → Space} {u : Space → ℝ}

open WallL2.Thin

theorem probe (op : IsOpen N) (sub : range i.toTestFace.map ⊆ N)
    {b : Label} (c : ContDiff ℝ 2 b) (p : Periodic b) :
    ∃ d : Space → ℝ, ContDiff ℝ 2 d ∧ HasCompactSupport d ∧ tsupport d ⊆ N ∧
      ∀ q, d (i.toTestFace.map q) = 0 ∧ _root_.gradient d (i.toTestFace.map q) = b q • i.N q := by
  have desc (x y : Plane) (h : i.toTestFace.map x = i.toTestFace.map y) : b x = b y := by
    obtain ⟨a,k,rfl⟩ := i.emb.injective x y h
    exact (periodic_add_int (f:=b) (fun q => by rcases q with ⟨r,s⟩; simpa using p.1 r s)
      (fun q => by rcases q with ⟨r,s⟩; simpa using p.2 r s) x a k).symm
  obtain ⟨d,cd,kd,dis,h⟩ := i.normal_trace_order (n:=2) (by norm_num) (a:=fun _ => 0)
    contDiff_const c (fun _ _ _ => rfl) desc op.isClosed_compl
      (disjoint_compl_left_iff_subset.mpr sub)
  refine ⟨d,cd,kd,disjoint_compl_left_iff_subset.mp dis,fun q => ⟨(h q).1,?_⟩⟩
  · have t : d ∘ i.toTestFace.map = fun _ => 0 := funext fun q => (h q).1
    have s := fderiv_comp q (cd.differentiable (by norm_num) (i.toTestFace.map q))
      (show DifferentiableAt ℝ i.toTestFace.map q from (i.ak _ trivial).differentiableAt)
    rw [t,fderiv_const_apply] at s
    have sur : Function.Surjective (fderiv ℝ i.tube (0,q)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank cartEquiv.toLinearEquiv.finrank_eq).mp
        (i.tube_imm i.normal_analytic q)
    apply ext_inner_right ℝ
    intro v
    obtain ⟨w,rfl⟩ := sur v
    have tang : ⟪gradient d (i.toTestFace.map q), fderiv ℝ i.toTestFace.map q w.2⟫ = 0 := by
      rw [inner_gradient_left]
      exact (DFunLike.congr_fun s w.2).symm
    rw [i.tube_deriv i.normal_analytic,real_inner_smul_left,inner_add_right,
      inner_add_right,tang,real_inner_comm (fderiv ℝ i.toTestFace.map q w.2) (i.N q),
      i.normal,real_inner_smul_right,real_inner_smul_right,inner_neg_right,
      inner_neg_right,(h q).2,real_inner_self_eq_norm_sq,i.unit]
    ring

theorem vanishes {d : Space → ℝ} (c : ContDiff ℝ 2 d) (k : HasCompactSupport d) :
    Tendsto (fun n => ∫ x in Ω, ‖_root_.gradient (flatten n ∘ d) x‖^2) atTop (𝓝 0) := by
  have h : HasCompactSupport (fun x => ‖_root_.gradient d x‖^2) :=
    (compact_gradient k).comp_left (g := fun z : Space => ‖z‖^2) (by simp)
  have a : IntegrableOn (fun x => ‖_root_.gradient d x‖^2) Ω :=
    (((gradient_test c).1.continuous.norm.pow 2).integrable_of_hasCompactSupport h).integrableOn
  rw [← integral_zero (α := Space) (G := ℝ) (μ := volume.restrict Ω)]
  apply tendsto_integral_of_dominated_convergence _ _ a
  · intro n
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact WallL2.Thin.bounded c n x
  · filter_upwards [ae_restrict_of_ae (on_zero c)] with x hx
    by_cases e : d x = 0
    · simp only [on_face c e,hx e,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)]
      exact tendsto_const_nhds
    simp_rw [grad c]
    simpa using (((decay e).smul_const (gradient d x)).norm.pow 2)
  intro n
  exact ((gradient_test ((WallL2.Thin.smooth n).comp c)).1.continuous.norm.pow 2).aestronglyMeasurable

end Persist.GraphMetric.HalfAudit
end PlasmaLean.Circular.Construction.Flow
