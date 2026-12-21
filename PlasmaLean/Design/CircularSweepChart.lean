/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixOrdered

/-! # Suspension in an analytic magnetic flow -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

variable (U : Plane → ℝ → Plane) (Z : ℝ → Plane) (ι : ℝ)

def suspend (x φ : ℝ) : Plane :=
  U (Z (x-turnAngle φ*ι)) (turnAngle φ)

theorem suspend_period (x φ : ℝ) :
    suspend U Z ι x (φ+2*π) = suspend U Z ι x φ := by
  simp only [suspend,turnAngle,toIcoMod_add_right]

structure Sweep (B : Space → Space) : Prop where
  launch : AnalyticOnNhd ℝ Z univ
  seam : ∀ x, ∀ t ∈ Ioo (-(2*π)) 0, U (Z (x+2*π*ι)) t = U (Z x) (t+2*π)
  smooth : ∀ x, ∀ t ∈ Ioo (-(2*π)) (2*π), AnalyticAt ℝ (fun y : Plane × ℝ => U y.1 y.2) (Z x,t)
  sol : ∀ x, ∀ t ∈ Ioo (-(2*π)) (2*π), HasDerivAt (U (Z x)) (speedOf B t (U (Z x) t)) t

variable {U Z ι} {B : Space → Space} (h : Sweep U Z ι B)
include h

theorem Sweep.chart (x t : ℝ) (ht : t ∈ Ioo (-(2*π)) (2*π)) :
    suspend U Z ι x t = U (Z (x-t*ι)) t := by
  rcases le_or_gt 0 t with pos|neg
  · have e : turnAngle t = t := (toIcoMod_eq_self two_pi_pos).mpr
      ⟨pos,by simpa using ht.2⟩
    simp only [suspend,e]
  have e : turnAngle t = t+2*π := by
    unfold turnAngle
    rw [← toIcoMod_add_right two_pi_pos 0 t]
    exact (toIcoMod_eq_self two_pi_pos).mpr ⟨by linarith [ht.1],by linarith⟩
  unfold suspend
  rw [e,← h.seam _ t ⟨ht.1,neg⟩]
  ring_nf

theorem Sweep.local_chart (φ : ℝ) :
    ∀ᶠ u in 𝓝 φ, ∀ x, suspend U Z ι x u =
      U (Z (x-(turnAngle φ+(u-φ))*ι)) (turnAngle φ+(u-φ)) := by
  have c : ContinuousAt (fun u => turnAngle φ+(u-φ)) φ := by fun_prop
  filter_upwards [c.eventually (isOpen_Ioo.mem_nhds (by simpa using turn_open φ))]
    with u hu x
  rw [← h.chart x _ hu]
  have per : Function.Periodic (suspend U Z ι x) (2*π) := suspend_period U Z ι x
  rw [show turnAngle φ+(u-φ) = u + (-toIcoDiv two_pi_pos 0 φ) • (2*π) by
    unfold turnAngle toIcoMod
    rw [neg_smul]
    ring,per.zsmul]

theorem Sweep.analytic :
    AnalyticOnNhd ℝ (fun v : ℝ × ℝ => suspend U Z ι v.1 v.2) univ := by
  rintro ⟨x,φ⟩ _
  let a := fun y : ℝ × ℝ => turnAngle φ+(y.2-φ)
  let v := fun y : ℝ × ℝ => (Z (y.1-a y*ι),a y)
  have c : ContDiff ℝ ⊤ Z := h.launch.contDiff
  have cv : ContDiff ℝ ⊤ v := by unfold v a; fun_prop
  have cf : AnalyticAt ℝ (fun y : Plane × ℝ => U y.1 y.2) (v (x,φ)) := by
    simpa [v,a] using h.smooth (x-turnAngle φ*ι) _ (turn_open φ)
  apply (cf.comp cv.contDiffAt.analyticAt).congr
  filter_upwards [continuousAt_snd.eventually (h.local_chart φ)] with y hy
  exact (hy y.1).symm

theorem Sweep.deriv (x φ : ℝ) :
    HasDerivAt (fun t => suspend U Z ι (x+t*ι) (φ+t))
      (speedOf B φ (suspend U Z ι x φ)) 0 := by
  have per : Function.Periodic (fun t => speedOf B t (suspend U Z ι x φ)) (2*π) := by
    intro t
    simp only [speedOf,position,circle,Axis.radial,angular,sin_add_two_pi,cos_add_two_pi]
  have eq : speedOf B (turnAngle φ) (suspend U Z ι x φ) = speedOf B φ (suspend U Z ι x φ) :=
    per.sub_zsmul_eq (toIcoDiv two_pi_pos 0 φ)
  have d := h.sol (x-turnAngle φ*ι) _ (turn_open φ)
  rw [← eq]
  have dd : HasDerivAt (U (Z (x-turnAngle φ*ι)))
      (speedOf B (turnAngle φ) (suspend U Z ι x φ)) (turnAngle φ+0) := by
    rw [add_zero]
    exact d
  have dh := dd.scomp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add (turnAngle φ))
  simp only [one_smul] at dh
  apply dh.congr_of_eventuallyEq
  have c : Tendsto (fun t => φ+t) (𝓝 0) (𝓝 φ) := by
    simpa using (show Continuous (fun t => φ+t) by fun_prop).tendsto 0
  filter_upwards [c.eventually (h.local_chart φ)] with t ht
  rw [ht,Function.comp_apply]
  ring_nf


end Persist

end PlasmaLean.Circular.Construction.Flow
