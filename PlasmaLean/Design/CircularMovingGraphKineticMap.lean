/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWorkDilation
public import PlasmaLean.Design.CircularMovingGraphAdmissibleLinear

/-! # Hilbert realization of the dilated kinetic mass -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

namespace Dilation

variable {K : Set Space} {n : ℕ} {j : Jet K n} {A B D E : Map3} {l : ℝ}
  (v : TraceVacuum l j A B D E) (H : Space → Space) (N M : Map3) (hc : ContinuousOn H K)

/-- The Hilbert space keeps the two plasma displacement fields separate. -/
abbrev KineticSpace :=
  WithLp 2 (ShellL2 (core v.R v.z) × ShellL2 (core v.S v.w \ core v.R v.z))

private theorem kinetic_mem {D K : Set Space} {F : Space → Space}
    (cp : IsCompact K) (sub : D ⊆ K) (c : Continuous F) :
    MemLp F 2 (volume.restrict D) := by
  apply (memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable).mpr
  exact ((c.norm.pow 2).continuousOn.integrableOn_compact cp).mono_set sub

theorem first_mem (u : motions v H N M hc) :
    MemLp u.val.2.2.1 2 (volume.restrict (core v.R v.z)) :=
  kinetic_mem v.dom.ci subset_closure (show Admissible v H N M u.val from u.property).cv.continuous

theorem second_mem (u : motions v H N M hc) :
    MemLp u.val.2.2.2.1 2 (volume.restrict (core v.S v.w \ core v.R v.z)) :=
  kinetic_mem v.dom.co (sdiff_subset.trans subset_closure)
    (show Admissible v H N M u.val from u.property).cw.continuous

def referenceMap : motions v H N M hc →ₗ[ℝ] KineticSpace v where
  toFun u := WithLp.toLp 2 ((first_mem v H N M hc u).toLp _, (second_mem v H N M hc u).toLp _)
  map_add' u w := by
    rw [← WithLp.toLp_add]
    exact congrArg (WithLp.toLp 2) (Prod.ext
      ((first_mem v H N M hc u).toLp_add (first_mem v H N M hc w))
      ((second_mem v H N M hc u).toLp_add (second_mem v H N M hc w)))
  map_smul' a u := by
    rw [← WithLp.toLp_smul]
    exact congrArg (WithLp.toLp 2) (Prod.ext
      (MemLp.toLp_const_smul a (first_mem v H N M hc u))
      (MemLp.toLp_const_smul a (second_mem v H N M hc u)))

/-- The factor √(L³) realizes the dilated mass in fixed reference coordinates. -/
def kineticMap (L : ℝ) : motions v H N M hc →ₗ[ℝ] KineticSpace v :=
  Real.sqrt (L^3) • referenceMap v H N M hc

private theorem norm_lp {D : Set Space} {F : Space → Space} (m : MemLp F 2 (volume.restrict D)) :
    ‖m.toLp F‖^2 = Load.energy D F := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [m.coeFn_toLp] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

/-- The exterior magnetic response carries no plasma inertia. -/
theorem kineticMap_norm {L : ℝ} (pl : 0 < L) (u : motions v H N M hc) :
    ‖kineticMap v H N M hc L u‖^2 = inertia v L u.val := by
  rw [inertia_scale v pl, kineticMap,LinearMap.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,
    sq_abs,Real.sq_sqrt (by positivity),WithLp.prod_norm_sq_eq_of_L2]
  exact congrArg (L^3 * ·) (congrArg₂ (· + ·) (norm_lp (first_mem v H N M hc u))
    (norm_lp (second_mem v H N M hc u)))

end Dilation
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
