/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTurnChart
public import PlasmaLean.Design.CircularTurnRegular

/-! # Suspension of a rigid magnetic return across the angular seam -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}


variable (F : Flow p (2*π)) (Z : ℝ → Plane) (ι : ℝ)

def turnAngle (φ : ℝ) := toIcoMod two_pi_pos 0 φ

theorem turn_mem (φ : ℝ) : turnAngle φ ∈ Ico 0 (2*π) := by
  simpa [turnAngle] using toIcoMod_mem_Ico two_pi_pos 0 φ

theorem turn_open (φ : ℝ) : turnAngle φ ∈ Ioo (-(2*π)) (2*π) :=
  ⟨(neg_neg_of_pos two_pi_pos).trans_le (turn_mem φ).1,(turn_mem φ).2⟩

def suspend (x φ : ℝ) : Plane :=
  F.u (Z (x-turnAngle φ*ι)) (turnAngle φ)

theorem suspend_period (x φ : ℝ) :
    F.suspend Z ι x (φ+2*π) = F.suspend Z ι x φ := by
  simp only [suspend,turnAngle,toIcoMod_add_right]

structure TurnData : Prop where
  cont : Continuous Z
  rot : ∀ x, F.returnMap (Z x) = Z (x+2*π*ι)
  seam : ∀ x, ∀ t ∈ Ioo (-(2*π)) 0, F.u (F.returnMap (Z x)) t = F.u (Z x) (t+2*π)
  smooth : ∀ x, ∀ t ∈ Ioo (-(2*π)) (2*π),
    ContDiffAt ℝ 1 (fun y : ℝ × Plane => F.u y.2 y.1) (t,Z x)
  sol : ∀ x, ∀ t ∈ Ioo (-(2*π)) (2*π),
    HasDerivAt (F.u (Z x)) (speed p t (F.u (Z x) t)) t

variable {F Z ι} (h : TurnData F Z ι)
include h

theorem TurnData.chart (x t : ℝ) (ht : t ∈ Ioo (-(2*π)) (2*π)) :
    F.suspend Z ι x t = F.u (Z (x-t*ι)) t := by
  rcases le_or_gt 0 t with pos|neg
  · have e : turnAngle t = t := (toIcoMod_eq_self two_pi_pos).mpr
      ⟨pos,by simpa using ht.2⟩
    simp only [suspend,e]
  have e : turnAngle t = t+2*π := by
    unfold turnAngle
    rw [← toIcoMod_add_right two_pi_pos 0 t]
    exact (toIcoMod_eq_self two_pi_pos).mpr ⟨by linarith [ht.1],by linarith⟩
  unfold suspend
  rw [e,← h.seam _ t ⟨ht.1,neg⟩,h.rot]
  ring_nf

theorem TurnData.local_chart (φ : ℝ) :
    ∀ᶠ u in 𝓝 φ, ∀ x, F.suspend Z ι x u =
      F.u (Z (x-(turnAngle φ+(u-φ))*ι)) (turnAngle φ+(u-φ)) := by
  have c : ContinuousAt (fun u => turnAngle φ+(u-φ)) φ := by fun_prop
  filter_upwards [c.eventually (isOpen_Ioo.mem_nhds (by simpa using turn_open φ))]
    with u hu x
  rw [← h.chart x _ hu]
  have per : Function.Periodic (F.suspend Z ι x) (2*π) := F.suspend_period Z ι x
  rw [show turnAngle φ+(u-φ) = u + (-toIcoDiv two_pi_pos 0 φ) • (2*π) by
    unfold turnAngle toIcoMod
    rw [neg_smul]
    ring,per.zsmul]

theorem TurnData.continuous : Continuous (Function.uncurry (F.suspend Z ι)) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x,φ⟩
  let a := fun y : ℝ × ℝ => turnAngle φ+(y.2-φ)
  let v := fun y : ℝ × ℝ => (a y,Z (y.1-a y*ι))
  have cv : Continuous v := by
    have := h.cont
    unfold v a
    fun_prop
  have sm : ContinuousAt (fun y : ℝ × Plane => F.u y.2 y.1) (v (x,φ)) := by
    simpa [v,a] using (h.smooth (x-turnAngle φ*ι) _ (turn_open φ)).continuousAt
  apply (sm.comp cv.continuousAt).congr
  filter_upwards [continuousAt_snd.eventually (h.local_chart φ)] with y hy
  exact (hy y.1).symm

theorem TurnData.deriv (x φ : ℝ) :
    HasDerivAt (fun t => F.suspend Z ι (x+t*ι) (φ+t))
      (speed p φ (F.suspend Z ι x φ)) 0 := by
  have per : Function.Periodic (fun t => speed p t (F.suspend Z ι x φ)) (2*π) := by
    intro t
    simp only [speed,velocity,position,circle,Axis.radial,angular,sin_add_two_pi,cos_add_two_pi]
  have eq : speed p (turnAngle φ) (F.suspend Z ι x φ) = speed p φ (F.suspend Z ι x φ) :=
    per.sub_zsmul_eq (toIcoDiv two_pi_pos 0 φ)
  have d := h.sol (x-turnAngle φ*ι) _ (turn_open φ)
  rw [← eq]
  have dd : HasDerivAt (F.u (Z (x-turnAngle φ*ι)))
      (speed p (turnAngle φ) (F.suspend Z ι x φ)) (turnAngle φ+0) := by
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

end PlasmaLean.Circular.Construction.Flow
