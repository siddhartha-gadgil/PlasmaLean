/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditSweepDifferential

/-! # Vacuum fields on the swept section band -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology Interval
open Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Persist
namespace Persist
open GraphMetric

namespace BandAction

def rho (B : Space → Space) (q : Cyl) := density B q.1 q.2.1 q.2.2
def jX (B : Space → Space) (q : Cyl) := fluxX B q.1 q.2.1 q.2.2
def jY (B : Space → Space) (q : Cyl) := fluxY B q.1 q.2.1 q.2.2

structure Window (B : Space → Space) (a : ℝ) : Prop where
  vac : VacuumField {x | infDist x mirrorAxis < a} B
  pos : 0 < a
  small : a < 1

variable {a : ℝ} {B : Space → Space} {q : Cyl}

theorem Window.point (d : Window B a) (m : q ∈ tube a) :
    infDist (Persist.point q) mirrorAxis < a := by
  change q.2.1^2 + q.2.2^2 < a^2 at m
  have pos : 0 < 1 + q.2.1 := by
    by_contra! h
    nlinarith [d.pos,d.small,sq_nonneg q.2.2]
  rw [Persist.point,axis_distance q.1 q.2 pos]
  exact (Real.sqrt_lt' d.pos).mpr m

theorem Window.smooth (d : Window B a) (m : q ∈ tube a) :
    ContDiffAt ℝ 2 (rho B) q ∧ ContDiffAt ℝ 2 (jX B) q ∧ ContDiffAt ℝ 2 (jY B) q := by
  have hf : ContDiffAt ℝ 2 (B ∘ Persist.point) q :=
    (d.vac.contDiffOn.contDiffAt (d.vac.isOpen.mem_nhds (d.point m))).comp q
      (by unfold Persist.point position circle; fun_prop)
  have co (i : Fin 3) := (contDiffAt_piLp 2).mp hf i
  have c : ContDiffAt ℝ 2 (fun w : Cyl => cos w.1) q := by fun_prop
  have s : ContDiffAt ℝ 2 (fun w : Cyl => sin w.1) q := by fun_prop
  have r : ContDiffAt ℝ 2 (fun w : Cyl => 1+w.2.1) q := by fun_prop
  exact ⟨(s.neg.mul (co 0)).add (c.mul (co 1)),
    r.mul ((c.mul (co 0)).add (s.mul (co 1))),r.mul (co 2)⟩

def axisY (B : Space → Space) (q : Cyl) := jY B (q.1,q.2.2,0)
def horizontal (B : Space → Space) (q : Cyl) := vertical (axisY B) (q.1,0,q.2.1)

def A (B : Space → Space) := vertical (rho B)
def C (B : Space → Space) := horizontal B - vertical (jX B)

theorem Window.horizontal (d : Window B a) (m : q ∈ tube a) :
    ContDiffAt ℝ 2 (BandAction.horizontal B) q ∧
    partialAt (BandAction.horizontal B) (0,1,0) q = jY B (q.1,q.2.1,0) ∧
    partialAt (BandAction.horizontal B) (0,0,1) q = 0 := by
  let r (z : Cyl) : Cyl := (z.1,0,z.2.1)
  have mr : r q ∈ tube a := by
    change q.2.1^2 + q.2.2^2 < a^2 at m
    change (0:ℝ)^2 + q.2.1^2 < a^2
    nlinarith [sq_nonneg q.2.2]
  have cy (z : Cyl) (mz : z ∈ tube a) : ContDiffAt ℝ 2 (axisY B) z := by
    have m' : (z.1,z.2.2,(0:ℝ)) ∈ tube a := by
      change z.2.1^2 + z.2.2^2 < a^2 at mz
      change z.2.2^2 + (0:ℝ)^2 < a^2
      nlinarith [sq_nonneg z.2.1]
    exact (d.smooth m').2.2.comp z
      (f := fun p : Cyl => (p.1,p.2.2,(0:ℝ))) (by fun_prop)
  obtain ⟨h,e⟩ := vertical_smooth cy mr
  refine ⟨h.comp q (f := r) (by unfold r; fun_prop),?_⟩
  let R : Cyl →L[ℝ] Cyl := (ContinuousLinearMap.fst ℝ ℝ Plane).prod
    ((0 : Cyl →L[ℝ] ℝ).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ Plane)))
  have hr : HasFDerivAt r R q := R.hasFDerivAt
  have dr := (h.differentiableAt (by norm_num)).hasFDerivAt.comp q hr
  change partialAt (vertical (axisY B) ∘ r) _ _ = _ ∧
    partialAt (vertical (axisY B) ∘ r) _ _ = _
  unfold partialAt
  rw [dr.fderiv]
  exact ⟨e,by change fderiv ℝ _ _ (0:Cyl) = 0; exact map_zero _⟩

end BandAction

end Persist
end PlasmaLean.Circular.Construction.Flow
