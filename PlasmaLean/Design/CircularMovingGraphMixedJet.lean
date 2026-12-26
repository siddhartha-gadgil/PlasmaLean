/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMixedFrame

/-! # First Cartesian derivatives of the angular jets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift


open scoped ContDiff

variable {U K : Set Space} {P Q R : AmbientShift} {v w z : gradientSpace U}
  (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
  (inq : ∀ t, Q.move t '' U = U)

theorem angularNormal_smooth (P Q : AmbientShift) : ContDiff ℝ ∞ (P.angularNormal Q) :=
  (crossBilinear.contDiff.comp P.generator_regular).clm_apply Q.generator_regular

theorem dualRow_smooth {A : Space → Space →L[ℝ] Space} {S : Space → Space}
    (ca : ContDiff ℝ ∞ A) (cs : ContDiff ℝ ∞ S) : ContDiff ℝ ∞ (dualRow A S) := by
  let adj : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  exact (adj.contDiff.comp ca).clm_apply cs

include mu inv inq

/-- Coupled flux recovery: if div(u + A v) = 0 and v already has Cartesian
derivatives, the two angular derivatives of u give its full first derivatives. -/
theorem coupled_H1 (ck : IsCompact K)
    (nz : ∀ x ∈ K, ⟪P.angularNormal Q x,P.angularNormal Q x⟫ ≠ 0)
    {A : Space → Space →L[ℝ] Space} (ca : ContDiff ℝ ∞ A) {u r s : gradientSpace U}
    (div : CoupledDiv A u v) (reg : VectorH (U ∩ K) 1 v)
    (hr : HasDerivAt (fun t => P.pullGradient U t u) r 0)
    (hs : HasDerivAt (fun t => Q.pullGradient U t u) s 0)
    (hw : HasDerivAt (fun t => P.pullGradient U t v) w 0)
    (hz : HasDerivAt (fun t => Q.pullGradient U t v) z 0) :
    VectorH (U ∩ K) 1 u := by
  have mk := mu.inter ck.measurableSet
  have cn := P.angularNormal_smooth Q
  have h1 := WindowH.one (fun _ cp => row_mem cp P.generator_regular.continuous u)
    (P.contraction_derivative mu inv hr)
  have h2 := WindowH.one (fun _ cp => row_mem cp Q.generator_regular.continuous u)
    (Q.contraction_derivative mu inq hs)
  have mn : WindowL2 U (fun x => ⟪P.angularNormal Q x,u.val x⟫) :=
    fun _ cp => row_mem cp cn.continuous u
  have h3 := WindowH.one (mn.add (matrix_row_mem cn.continuous ca.continuous v))
    (fun T => P.coupled_normal Q T mu inv inq (ca.of_le (by simp)) div hr hs hw hz)
  have h4 := (h3.restrict mu mk inter_subset_left).sub (reg.row (dualRow_smooth ca cn))
  apply vectorH_frame mu ck P.generator_regular Q.generator_regular cn nz
    (h1.restrict mu mk inter_subset_left) (h2.restrict mu mk inter_subset_left)
  exact h4.restrict_eq mk mk (Subset.refl _) (by
    intro x _
    simp only [Pi.sub_apply,Pi.add_apply,dualRow_pair,add_sub_cancel_right])

open GraphMetric
variable {n : ℕ} {work : (Space → Space) → ℝ}

omit mu inq in
theorem orbitJet_rate (h : RegularField n U work v) (hn : 2 ≤ n) :
    HasDerivAt (fun t => P.pullGradient U t v) (P.orbitJet v) 0 :=
  (((h.angular P inv).of_le (by exact_mod_cast hn : (2 : WithTop ℕ∞) ≤ n)).differentiable
    (by norm_num) 0).hasDerivAt

/-- Arbitrary angular generators commuting with the chosen frame have H¹ jets. -/
theorem orbitJet_H1 (ck : IsCompact K)
    (nz : ∀ x ∈ K, ⟪P.angularNormal Q x,P.angularNormal Q x⟫ ≠ 0)
    (inr : ∀ t, R.move t '' U = U)
    (rp : ∀ t s x, R.move t (P.move s x) = P.move s (R.move t x))
    (rq : ∀ t s x, R.move t (Q.move s x) = Q.move s (R.move t x))
    (h : RegularField n U work v) (hn : 2 ≤ n) (reg : VectorH (U ∩ K) 1 v) :
    VectorH (U ∩ K) 1 (R.orbitJet v) := by
  have div : CoupledDiv R.metricJet (R.orbitJet v) v :=
    fun _ c k sub => R.orbit_div mu inr h.div (orbitJet_rate inr h hn) c k sub
  exact coupled_H1 mu inv inq ck nz R.metricJet_regular div reg
    (orbitJet_derivative mu inr inv rp h hn) (orbitJet_derivative mu inr inq rq h hn)
    (orbitJet_rate inv h hn) (orbitJet_rate inq h hn)

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
