/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallInverseBand

/-! # Uniform value and tangent estimates in inverse coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory



open Persist Metric Filter Topology

theorem back_estimate {D : Plane → Plane} {s : ℝ} (ps : 0 < s)
    (ad : AnalyticOnNhd ℝ D (flatBand s)) (dd : degree D) (fix : ∀ x, D (x,0) = (x,0))
    (τ : ℝ) (pt : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (x : ℝ) (y v : Plane), dist y (x,0) ≤ δ → dist v (1,0) ≤ δ →
      dist (D y) (x,0) ≤ τ ∧ dist (fderiv ℝ D y v) (1,0) ≤ τ := by
  let G := fun p : Plane × Plane => (D p.1-p.1,fderiv ℝ D p.1 p.2)
  let A := fun x : ℝ => (((x,0),(1,0)):Plane × Plane)
  let a := (((0:Plane),(1,0)):Plane × Plane)
  let k := ((((2*π,0):Plane),0):Plane × Plane)
  have per (p) : G (p+k) = G p := by
    have dp (q) : fderiv ℝ D (q+((2*π,0):Plane)) = fderiv ℝ D q := by
      rw [← fderiv_comp_add_right,funext dd,fderiv_add_const]
    simp only [G,k,Prod.fst_add,Prod.snd_add,add_zero,dd _,add_sub_add_right_eq_sub,dp]
  let F := fun (x r _ : ℝ) => ∀ p ∈ closedBall (A x) r, dist (G p) a ≤ τ/2
  have pF (r M) : Function.Periodic (fun t => F t r M) (2*π) := by
    intro t
    have e : A (t+2*π) = A t+k := by simp [A,k,Prod.mk_add_mk]
    simp only [F,e]
    apply propext
    constructor
    · intro h p hp
      rw [← per p]
      exact h (p+k) (by simpa [mem_closedBall] using hp)
    · intro h p hp
      have m : p-k ∈ closedBall (A t) r := by
        rw [mem_closedBall,← dist_add_right _ _ k,sub_add_cancel]
        exact hp
      rw [← sub_add_cancel p k,per]
      exact h _ m
  have ca : Continuous A := by unfold A; fun_prop
  have loc (t : ℝ) : ∃ r M, 0 < r ∧ ∀ᶠ u in 𝓝 t, F u r M := by
    have c : ContDiffAt ℝ 1 D (t,0) := (ad _ (by simpa [flatBand,band] using ps)).contDiffAt
    have h : HasDerivAt (fun t : ℝ => ((t,0):Plane)) (1,0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t 0)
    have j := (c.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t h
    rw [show D ∘ (fun x : ℝ => ((x,0):Plane)) = (fun x => (x,0)) from funext fix] at j
    have ga : G (A t) = a := by simp [G,A,a,fix,j.unique h]
    have cg : ContinuousAt G (A t) :=
      ((c.continuousAt.comp (x := A t) continuousAt_fst).sub continuousAt_fst).prodMk
        (((c.continuousAt_fderiv one_ne_zero).comp (x := A t) continuousAt_fst).clm_apply continuousAt_snd)
    obtain ⟨r,pr,sub⟩ := nhds_basis_closedBall.mem_iff.mp
      (cg.preimage_mem_nhds (ga.symm ▸ closedBall_mem_nhds a (half_pos pt)))
    refine ⟨r/2,0,half_pos pr,?_⟩
    filter_upwards [ca.continuousAt.preimage_mem_nhds
      (closedBall_mem_nhds (A t) (half_pos pr))] with u hu
    intro p hp
    rw [← ga]
    exact sub (a := p) ((dist_triangle _ (A u) _).trans
      ((add_le_add (mem_closedBall.mp hp) (mem_closedBall.mp hu)).trans (by rw [add_halves])))
  obtain ⟨d,_,pd,bd⟩ := periodic_bound F pF
    (fun _ _ _ _ _ h _ hd _ p hp => h p (closedBall_subset_closedBall hd hp)) loc
  refine ⟨min d (τ/2),lt_min pd (half_pos pt),?_⟩
  intro x y v hy hv
  have m := bd x (y,v) (by rw [mem_closedBall,Prod.dist_eq]
                           exact (max_le hy hv).trans (min_le_left _ _))
  rw [Prod.dist_eq,max_le_iff] at m
  have val : dist (D y) y ≤ τ/2 := by simpa [G,a,dist_eq_norm] using m.1
  exact ⟨(dist_triangle _ y _).trans
    ((add_le_add val (hy.trans (min_le_right _ _))).trans (by rw [add_halves])),
    m.2.trans (half_le_self pt.le)⟩

end PlasmaLean.Circular.Construction.Flow.RotationSeries
