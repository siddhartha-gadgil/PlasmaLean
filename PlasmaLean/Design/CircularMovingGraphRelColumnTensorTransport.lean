/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTensorAngular

/-! # Streaming and diffusion of a separated test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

variable {L : ℝ} {P : Parameters} {s : Rel.Transfer.Sensors} {u : Cell}
    {rate : Fin 6 → ℝ → ℝ} {f : Species.Momentum → ℝ} {ψ : ℝ × Space → ℝ}

def lorentzWeight (e : ℝ) (X Y : Space) (f : Species.Momentum → ℝ) (y : Species.Momentum) :=
  fderiv ℝ (fun p => f (y.1,p)) y.2 (charges e y.1 • (X + cross (Kinetic.velocity y) Y))

theorem tensor_streaming (hf : Kinetic.Probe f) (c : ContDiff ℝ 1 ψ)
    (e : ℝ) (X Y : Space) (z : ℝ × Space) (y : Species.Momentum) :
    Pulse.Transport.streaming masses (charges e) (tensor ψ f) z.1 z.2 (values X Y) y =
    f y * fderiv ℝ ψ z (1,0) + fderiv ℝ ψ z (0,Kinetic.velocity y) * f y +
    lorentzWeight e X Y f y * ψ z := by
  have re : readE (Species.electric X) = X := by
    ext i
    fin_cases i <;> simp [readE, Species.electric]
  have rb : readB (Species.electric X) = 0 := by
    ext i
    fin_cases i <;> simp [readB, Species.electric]
  let tx := (ContinuousLinearMap.fst ℝ ℝ Point).prod
    ((ContinuousLinearMap.fst ℝ Space Space).comp (ContinuousLinearMap.snd ℝ ℝ Point))
  let pp := (ContinuousLinearMap.snd ℝ Space Space).comp (ContinuousLinearMap.snd ℝ ℝ Point)
  let w : ℝ × Point := (z.1,z.2,y.2)
  have dx := (c.differentiable one_ne_zero (tx w)).hasFDerivAt.comp w tx.hasFDerivAt
  have dy := ((hf y.1).1.differentiable (by simp) (pp w)).hasFDerivAt.comp w pp.hasFDerivAt
  have de : fderiv ℝ (tensor ψ f y.1) w = _ := (dx.mul dy).fderiv
  unfold Pulse.Transport.streaming
  rw [Pulse.Transport.kick_eq]
  simp only [values,re,rb,zero_add]
  rw [de]
  change ψ z * lorentzWeight e X Y f y + f y * fderiv ℝ ψ z (1,Kinetic.velocity y) = _
  rw [show ((1:ℝ),Kinetic.velocity y) = (1,0) + (0,Kinetic.velocity y) by simp, map_add]
  ring

theorem tensor_transport (h : StoppedCell P s L u) (hf : Kinetic.Probe f)
    (c : ContDiff ℝ 1 ψ) (sg : Pulse.Sample.Singular L rate)
    (e : ℝ) (X Y : Space) (z : ℝ × Space) :
    transport3 f e X Y (fun i p => rate i ‖p‖) u ψ z =
      integralTest (Pulse.Transport.streaming masses (charges e) (tensor ψ f) z.1 z.2
        (values X Y)) u + Pulse.Sample.cellLap (tensor ψ f) rate (WithLp.toLp 2 z) u := by
  have a := h.integrable (φ := f) fun i => (hf i).1.continuous
  have b := h.integrable (φ := fun y => fderiv ℝ ψ z (0,Kinetic.velocity y) * f y)
    fun i => ((fderiv ℝ ψ z).continuous.comp (continuous_const.prodMk
      (V_smooth (masses_pos i)).continuous)).mul (hf i).1.continuous
  have d := h.integrable (φ := lorentzWeight e X Y f) fun i =>
    ((hf i).1.continuous_fderiv (by simp)).clm_apply
      ((continuous_const.add (continuous_cross.comp
        ((V_smooth (masses_pos i)).continuous.prodMk continuous_const))).const_smul (charges e i))
  have act : integralTest (Kinetic.action e X Y (fun i p => rate i ‖p‖) f) u =
      integralTest (lorentzWeight e X Y f) u + integralTest (angleWeight rate f) u := by
    unfold integralTest
    rw [← integral_add d (angle_integrable h hf sg)]
    apply integral_congr_ae
    exact ae_of_all _ fun y => mul_add (u y) _ _
  rw [transport3,tensor_angle h hf sg,act,add_mul,← add_assoc]
  unfold integralTest
  rw [← integral_mul_const,← integral_mul_const,← integral_add (a.mul_const _) b,
    ← integral_add (a.mul_const (fderiv ℝ ψ z (1,0)) |>.add b |>.congr (ae_of_all _ (fun y => (rfl : _ = u y * f y * fderiv ℝ ψ z (1,0) + u y * (fderiv ℝ ψ z (0,Kinetic.velocity y) * f y))))) (d.mul_const _)]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [tensor_streaming hf c]
  ring

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
