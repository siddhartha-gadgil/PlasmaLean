/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditWindingPhysical

/-! # Positive-branch pressure equation and inverse labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace WindingAudit

variable {s E L x : ℝ} {l l₀ : Labels} {f : ComplexMetric} {t : ℂ}

/-- The angular motion is straight in the coordinates of `l`.
The physical potential is defined on the inverse chart. -/
structure Solution (f : ComplexMetric) (t : ℂ) (x s : ℝ) (l : Labels) (A : Angular) : Prop where
  shift : Shifts l s
  X : AnalyticOnNhd ℂ l.X (strip s)
  W : AnalyticOnNhd ℂ l.W (strip s)
  jac : ∀ z ∈ strip s, ‖(l.state z).2.2.1 - 1‖ ≤ 1/4
  straight : ∀ z ∈ strip s, JetData.winding x (f.V t z) (l.state z) = 0
  inverse : AnalyticOnNhd ℂ A (strip (s/2))
  label : ∀ z ∈ strip (s/2), l.X (A z,z.2) = z.1 ∧ (A z,z.2) ∈ strip s
  unique : ∀ z ∈ strip (s/2), ∀ b, (b,z.2) ∈ strip s → l.X (b,z.2) = z.1 → b = A z
  potential : AnalyticOnNhd ℂ (WindingAudit.potential l A) (strip (s/2))
  hj : ∀ z ∈ strip (s/2), let F := WindingAudit.potential l A
    let P := fderiv ℂ F z (1,0)
    f.Good t z (z.1,P) ∧ fderiv ℂ F z (0,1) + f.H t z (z.1,P) = 0
  real : t.im = 0 → l.real ∧ RealTrace A ∧ RealTrace (WindingAudit.potential l A)

theorem solve (p : 0 < s) (i : l₀.X = Prod.fst) (c : Close l l₀ s L E x)
    (d : Shifts l s) (tiny : E/2 < s/8) (cap : E ≤ 1/2) (rt : t.im = 0 → l.real)
    (jac : ∀ z ∈ strip s, ‖(l.state z).2.2.1 - 1‖ ≤ 1/4)
    (eq : ∀ z ∈ strip s, JetData.energy (f.H t z) (l.state z) = 0 ∧
      JetData.winding x (f.V t z) (l.state z) = 0)
    (good : ∀ z ∈ strip s, f.Good t z (Setup.position (l.state z))) :
    ∃ A, Solution f t x s l A := by
  have bd := c.near
  rw [i] at bd
  have h (z) (hz : z ∈ strip s) :
      ‖fderiv ℂ l.X z - ContinuousLinearMap.fst ℂ ℂ ℂ‖ ≤ 1/2 := by
    simpa only [dist_eq_norm,hasFDerivAt_fst.fderiv] using (bd z hz).2.2.1.trans cap
  obtain ⟨A,a,r,k⟩ := inverse p c.x (fun _ m => (bd _ m).1) h tiny
  have j (z) (m : z ∈ strip (s/2)) := (k _ m).2.2.1
  refine ⟨A,d,c.x,c.y,jac,fun _ m => (eq _ m).2,a,
    fun _ m => ⟨(k _ m).1,j _ m⟩,fun _ m => (k _ m).2.2.2,?_,?_,?_⟩
  · intro z m
    exact (c.y _ (j _ m)).comp (f := fun z => (A z,z.2)) ((a _ m).prod analyticAt_snd)
  · intro z m
    have n : (l.state (A z,z.2)).2.2.1 ≠ 0 := by
      intro e
      have g := jac _ (j _ m)
      rw [e,zero_sub,norm_neg,norm_one] at g
      norm_num at g
    obtain ⟨u,v⟩ := physical_form m (a _ m) (c.x _ (j _ m)) (c.y _ (j _ m))
      (fun _ e => (k _ e).1) n (eq _ (j _ m)).1
    dsimp only
    rw [u]
    refine ⟨?_,v⟩
    have b := good _ (j _ m)
    have q : (l.state (A z,z.2)).1 = z.1 := (k _ m).1
    rw [Setup.position,q] at b
    exact ⟨b.a,b.b,b.c,b.e,b.nz,b.slit⟩
  intro y
  have re := r (rt y).1
  refine ⟨rt y,re,fun x v => ?_⟩
  have w : ((A (x,v)).re:ℂ) = A (x,v) := Complex.ext rfl (re x v).symm
  simpa only [potential,w] using (rt y).2 (A (x,v)).re v

end WindingAudit
end PlasmaLean.Circular.CoilControl.Newton
