/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditShapeInterior

/-! # Dipole and linked-circle detection of the outer component -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped Interval
namespace ShapeAudit

open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PhaseData Stress Metric Persist RotationSeries
open Frequency CoilControl.SmoothBoundary CurvedFace ShapeDerivative TraceProduct
open scoped RealInnerProductSpace ContDiff

variable {i o : CurvedFace} {h k : Label} {K : Set Space} [CompactSpace ↥K]
  {n : ℕ} {μ : ℝ}

theorem exterior_detect (oo : o.Outward (core o.R o.z))
    (cover : core o.R o.z ⊆ K) (small : ∀ x ∈ K, Metric.infDist x mirrorAxis < 1)
    (po : ∀ a u, 0 < o.R a u) (hp : 0 < μ) (v : ShapeDerivative i o h k)
    (ck : ContDiff ℝ 2 k) (pk : SmoothBoundary.Periodic k)
    (test : ∀ z : CoilControl.Frame K, ∃ d : Correction o μ z.centre z.u z.v,
      o.pressureResponse k (dipole μ z.centre z.u z.v + d.b.Y) = 0)
    (control : ∃ φ : Space → ℝ, (∀ q, ContDiffAt ℝ 1 φ (o.toTestFace.map q)) ∧
       o.pressureResponse k (linkField μ 1 + gradient φ) = 0) : k = 0 := by
  have cp : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have cov := closure_minimal cover cp.isClosed
  have co := cp.of_isClosed_subset isClosed_closure cov
  have ax : circle 0 ∈ core o.R o.z := by
    obtain ⟨δ,pδ,go⟩ := oo
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(go _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)
  have inc : range o.toTestFace.map ⊆ K := by
    rw [o.closure_core_eq oo] at cov
    exact subset_union_right.trans cov
  have thin := o.thin_of_cover po inc small
  have ev (z : CoilControl.Frame K) : ∃ t : ℝ,
      μ/4 * Newtonian.mass * ⟪v.outside.Y z.centre,cross z.u z.v⟫ = (0 : ℝ →ₗ[ℝ] ℝ) t := by
    obtain ⟨d,e⟩ := test z
    refine ⟨0,?_⟩
    exact (o.adjoint_formula oo ax co ck pk v.outside v.finite v.outerTrace d
      (fun hz => z.outside (cov hz))).symm.trans e
  have resp := o.adjoint_test oo cover small hp ck pk.first pk.second v.outside
    v.outerTrace.outer_flux (0 : ℝ →ₗ[ℝ] ℝ) ev
  obtain ⟨w,ρ,u,_,wei,pos,cw,wa,wu,cu,ua,uu,first,last⟩ :=
    o.outer_tests μ ck pk.first pk.second (R := (0 : ℝ →ₗ[ℝ] ℝ)) resp control
  obtain ⟨r,cr,ra,ru,eq⟩ := normalized_link o.periodic_c2 thin hp o.ω cu ua uu
  have z := single_test («ω» := o.ω) cw wa wu first
  refine meridian_kills o.irr (cw.differentiable (by norm_num)) wa wu z wei pos cr ra ru ?_
  have n := div_ne_zero (link_axis_neg hp).ne two_pi_pos.ne'
  refine (mul_eq_zero.mp ?_).resolve_left n
  simp_rw [eq, mul_left_comm _ (axisPeriod (linkField μ 1)/(2*π)),
    intervalIntegral.integral_const_mul] at last
  exact last

end ShapeAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
