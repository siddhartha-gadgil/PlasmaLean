/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGateControl
public import PlasmaLean.Design.CircularMovingGraphRelGateMoment
public import PlasmaLean.Design.CircularMovingGraphRelReactionConservation
public import PlasmaLean.Design.CircularMovingGraphRelMildPhysical

/-! # Exact total-energy cancellation for the controlled source -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
open Fields MeasureTheory Set Mild Flight.Species RelFiber
open Kernel.Local.Reaction (Parameters)
namespace Window
theorem rest_zero (w : Window) {m cap : ℝ} (a : Profile m cap) (i j : Fin 6)
    {u : Cell} (h : Box w.M u) (e : masses i = masses j) :
    w.changeMoment a i j u (fun y => masses y.1) = 0 := by
  simp only [changeMoment,integral_mul_const,a.unit,one_mul,number,h.fix,e,sub_self]
end Window

namespace Sensors

variable (s : Sensors) (b : Calibrated) (P : Parameters)

def loss (t : ℝ) (u : Cell) := (s.theta b).value t u * (s.coldPower b P).val t u

theorem control_kinetic (t : ℝ) {u : Cell} (h : Box s.v.M u) :
    (∫ y, (s.gain b P t u - shift P • u : Cell) y * Window.kineticTest y ∂μ) =
      -s.loss b P t u := by
  have g : Box s.w.M u := s.shared.symm ▸ h
  have a := s.w.net_energy s.v b (by norm_num : (0:ℝ) < 0.6) (s.theta b)
    (s.coldPower b P) (s.w.heating s.band) (by norm_num : (0:ℝ) ≤ 4)
    (s.v.gate_cap b s.w (s.fast_le b)) (s.v.gate_active b) t g h
  refine a.trans ?_
  unfold loss
  by_cases z : (s.theta b).value t u = 0
  · simp [z]
  have d := (s.v.gate_live b z).1
  unfold Window.charged at d
  have n : s.w.number 4 u ≤ 4 := by
    linarith [s.fast_le b u,s.v.number_nonneg b 0 u,s.v.number_nonneg b 1 u,
      s.v.number_nonneg b 2 u,s.v.number_nonneg b 3 u]
  have e := (s.w.feedback_eq b P n).1
  unfold Window.fastK Window.weighted at e
  rw [g.fix] at e
  rw [show (s.w.heating s.band).val t u = s.w.De u from rfl,e]
  ring

theorem control_energy (t : ℝ) {u : Cell} (h : Box s.v.M u) :
    Integrable (fun y => (s.gain b P t u - shift P • u : Cell) y *
      Collision.H (masses y.1) y.2) μ ∧
    (∫ y, (s.gain b P t u - shift P • u : Cell) y * Collision.H (masses y.1) y.2 ∂μ) =
      -s.loss b P t u := by
  have g : Box s.w.M u := s.shared.symm ▸ h
  have a := s.w.net_test s.v b (s.alphaRate b) (s.coldRate b P) (s.hotRate b) t g h
  have i := (a (fun y => Collision.H (masses y.1) y.2) (by intro j; unfold Collision.H; fun_prop)).1
  obtain ⟨j,d⟩ := a (fun y => masses y.1) (fun _ => continuous_const)
  rw [s.w.rest_zero b.ash 4 3 g rfl,s.v.rest_zero b.low 2 2 h rfl,
    s.v.rest_zero b.high 2 2 h rfl] at d
  simp only [mul_zero,add_zero] at d
  refine ⟨i,?_⟩
  have eq := integral_sub i j
  simp only [← mul_sub,d,sub_zero] at eq
  exact eq.symm.trans (s.control_kinetic b P t h)

open Kernel.Local.Reaction (activated activated_energy activated_integrable shifted)

theorem combined_energy (t : ℝ) {u : Cell} (h : Box s.v.M u) :
    (∫ y, (combined P (s.theta b) (s.gain b P) t u - (P.loss + shift P) • u : Cell) y *
      Collision.H (masses y.1) y.2 ∂μ) = -s.loss b P t u := by
  let A := activated P (Or.inl rfl) (s.theta b) t u
  let B := s.gain b P t u - shift P • u
  have e : combined P (s.theta b) (s.gain b P) t u - (P.loss + shift P) • u = A + B := by
    unfold combined Mild.reaction Kernel.Local.Reaction.shifted A B
    rw [add_smul]
    abel
  have a := activated_integrable P u (Or.inl rfl) (s.theta b) t
    (φ:=fun i => Collision.H (masses i)) (by intro i; unfold Collision.H; fun_prop)
  obtain ⟨j,d⟩ := s.control_energy b P t h
  rw [e]
  refine Eq.trans (integral_congr_ae (g := fun y =>
    A y * Collision.H (masses y.1) y.2 + B y * Collision.H (masses y.1) y.2) ?_) ?_
  · filter_upwards [Lp.coeFn_add A B] with y f
    rw [f,Pi.add_apply,add_mul]
  unfold A B
  rw [integral_add a j,activated_energy,d,zero_add]

end Sensors
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
