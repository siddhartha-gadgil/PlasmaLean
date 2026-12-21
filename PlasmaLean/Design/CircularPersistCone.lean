/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistComplex

/-! # A uniform positive angular derivative near the reference tangent -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

open Metric

theorem cone {T : Plane → Plane} {Y : ℝ → Plane}
    (d : ∀ q, T (q+((2*π,0):Plane)) = T q + ((2*π,0):Plane))
    (deg : ∀ t, Y (t+2*π) = Y t + ((2*π,0):Plane)) (a : ContDiff ℝ 1 Y)
    (an : ∀ t, AnalyticAt ℝ T (Y t)) (pos : ∀ t, 0 < (fderiv ℝ T (Y t) (deriv Y t)).1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t (q v : Plane), dist q (Y t) ≤ δ →
      dist v (deriv Y t) ≤ δ → 0 < (fderiv ℝ T q v).1 := by
  let F := fun (t r _ : ℝ) => ∀ q v : Plane, dist q (Y t) ≤ r →
    dist v (deriv Y t) ≤ r → 0 < (fderiv ℝ T q v).1
  let k : Plane := (2*π,0)
  have dp (q) : fderiv ℝ T (q+k) = fderiv ℝ T q := by
    rw [← fderiv_comp_add_right,funext d,fderiv_add_const]
  have per (r M) : Function.Periodic (fun t => F t r M) (2*π) := by
    intro t
    have p : deriv Y (t+2*π) = deriv Y t := by
      rw [deriv,deriv,← fderiv_comp_add_right,funext deg,fderiv_add_const]
    simp only [F,p,deg]
    apply propext
    constructor
    · intro h q v hq hv
      rw [← dp]
      exact h _ v (by simpa only [k,dist_add_right] using hq) hv
    · intro h q v hq hv
      have m : dist (q-k) (Y t) ≤ r := by
        rw [← dist_add_right _ _ k,sub_add_cancel]
        exact hq
      simpa only [sub_add_cancel] using (show 0 < (fderiv ℝ T (q-k+k) v).1 by
        rw [dp]; exact h _ v m hv)
  let Z := fun t => (Y t,deriv Y t)
  have cz : Continuous Z := a.continuous.prodMk (a.continuous_deriv le_rfl)
  have loc (t : ℝ) : ∃ r M, 0 < r ∧ ∀ᶠ u in 𝓝 t, F u r M := by
    have df : ContDiffAt ℝ 1 T (Y t) := (an t).contDiffAt
    have cf : ContinuousAt (fun x : Plane × Plane => (fderiv ℝ T x.1 x.2).1) (Z t) :=
      (((df.continuousAt_fderiv one_ne_zero).comp (x := Z t) continuousAt_fst).clm_apply
        continuousAt_snd).fst
    obtain ⟨r,pr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (cf.eventually (lt_mem_nhds (pos t)))
    refine ⟨r/2,0,half_pos pr,?_⟩
    filter_upwards [cz.continuousAt.preimage_mem_nhds
      (closedBall_mem_nhds (Z t) (half_pos pr))] with u hu
    intro q v hq hv
    apply sub (a := (q,v))
    have small : dist (q,v) (Z u) ≤ r/2 := by rw [Prod.dist_eq]; exact max_le hq hv
    exact (dist_triangle _ (Z u) _).trans
      ((add_le_add small (mem_closedBall.mp hu)).trans (by rw [add_halves]))
  obtain ⟨δ,_,pd,bd⟩ := RotationSeries.periodic_bound F per
    (fun _ _ _ _ _ h _ hd _ q v hq hv => h q v (hq.trans hd) (hv.trans hd)) loc
  exact ⟨δ,pd,bd⟩

end PlasmaLean.Circular.Construction.Flow.Persist
