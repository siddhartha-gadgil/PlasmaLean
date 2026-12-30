/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditIncidentTensor

/-! # A regular volume field through the current sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open PlasmaLean.Circular.Construction.Flow.Persist
open Stress Fields.QSRank SmoothBoundary Forms Control Newtonian
open InnerProductSpace Module
open scoped Laplacian
namespace IncidentAudit
variable {B : Space → Space} {V : Set Space}

def integrand (B : Space → Space) (v y x : Space) :=
  error B v x (-inverseCube (x-y))

theorem div_regular (c : ContDiff ℝ 3 B) : ContDiff ℝ 2 (fieldDiv B) := by
  have d := c.fderiv_right (m := 2) le_rfl
  refine ContDiff.sum (f := fun j x => fderiv ℝ B x (coordVec j) j) (s := Finset.univ) ?_
  intro j _
  exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (d.clm_apply contDiff_const)

theorem regular (c : ContDiff ℝ 3 B) (vac : VacuumField V B)
    (v : Space) (x : Space × Space) (m : x.1 ∈ V) :
    ContDiffAt ℝ 2 (Function.uncurry (integrand B v)) x := by
  by_cases h : x.2 ∈ V
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (vac.isOpen.mem_nhds h)] with y hy
    exact vanishes (vac.div_eq_zero _ hy) (vac.curl_eq_zero _ hy) v _
  have ne : x.2 - x.1 ≠ 0 := sub_ne_zero.mpr (fun e => h (e.symm ▸ m))
  have d : ContDiffAt ℝ 2 (fun z : Space × Space => z.2-z.1) x :=
    contDiffAt_snd.sub contDiffAt_fst
  have p : ContDiffAt ℝ 2 (fun z : Space × Space => -inverseCube (z.2-z.1)) x :=
    ((((d.norm ℝ ne).pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr ne))).smul d).neg
  have dk := ((c.fderiv_right (m := 2) le_rfl).comp contDiff_snd).contDiffAt (x := x)
  have div := ((div_regular c).comp contDiff_snd).contDiffAt (x := x)
  exact (((p.inner ℝ contDiffAt_const).mul div).sub
    (p.inner ℝ (dk.clm_apply contDiffAt_const))).add
      ((dk.clm_apply p).inner ℝ contDiffAt_const)

def response (D : Set Space) (B : Space → Space) (y : Space) : Space :=
  WithLp.toLp 2 fun j => (∫ x in D, integrand B (coordVec j) y x) / mass

theorem response_smooth (c : ContDiff ℝ 3 B) (vac : VacuumField V B)
    {D : Set Space} (cp : IsCompact (closure D)) :
    ContDiffOn ℝ 2 (response D B) V := by
  rw [contDiffOn_piLp]
  intro j
  have reg : ContDiffOn ℝ 2 (Function.uncurry (integrand B (coordVec j)))
      (V ×ˢ closure D) := fun z hz => (regular c vac _ z hz.1).contDiffWithinAt
  have f := ContDiffOn.parametric_integral (μ := volume) (f := integrand B (coordVec j))
    (𝕜 := ℝ) (n := 2) vac.isOpen cp subset_closure reg
    ((measure_mono subset_closure).trans_lt cp.measure_lt_top).ne
  exact f.div_const _
end IncidentAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
