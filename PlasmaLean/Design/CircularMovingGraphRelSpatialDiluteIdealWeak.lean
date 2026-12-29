/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteIdealMotion

/-! # Weak equations at the true mass and pressure scales -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

open Bath.Burn.Rel.Mild.Pulse.Spatial Stress
namespace Dilated

namespace Physical
open Device.LaunchSI Bath.Burn Bath.Burn.Rel Bath.Burn.Rel.Mild
open GraphMetric.Dilation WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    {u : WallData v H pulsePermeability p q b i o U V D W Ψ C}
    {ρ σ γ : ℝ} {s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1}
    (e : Evolution u s) {L a : ℝ} (pl : 0 < L)

/-- Weak scalar equations expressed in physical time against the full
classical core. The second component is the physical mass-weighted velocity. -/
structure Weak (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1) (pl : 0 < L) (a : ℝ)
    (x : s.V) (y : Velocity v L) (f : ℝ → s.V) (g : ℝ → Velocity v L) : Prop where
  u_zero : f 0 = x
  w_zero : g 0 = y
  cu : Continuous f
  cw : Continuous g
  du : ∀ w : Motion i o Ψ, ∀ t,
    HasDerivAt (fun r => ⟪embed s pl a (s.i w),embed s pl a (f r)⟫)
      ⟪embed s pl a (s.i w),g t⟫ t
  dw : ∀ w : Motion i o Ψ, ∀ t,
    HasDerivAt (fun r => ⟪embed s pl a (s.i w),g r⟫)
      ((form s L a (f t - s.i w) - form s L a (f t + s.i w))/4) t


private theorem divided (ha : 0 < a) {t d : ℝ} {f : ℝ → ℝ} :
    HasDerivAt (fun r => f r / a^2) (d / a^2) t ↔ HasDerivAt f d t := by
  refine ⟨fun h => ?_,fun h => h.div_const _⟩
  have e (z : ℝ) : z / a^2 * a^2 = z := div_mul_cancel₀ z (pow_ne_zero 2 ha.ne')
  convert! h.mul_const (a^2) using 1
  · exact funext fun y => (e _).symm
  exact (e _).symm

theorem inner_embed (x y : s.V) :
    ⟪embed s pl a x,embed s pl a y⟫ =
      ⟪displacement s pl x,displacement s pl y⟫ / a^2 := by
  change ⟪a⁻¹ • displacement s pl x,a⁻¹ • displacement s pl y⟫ = _
  rw [real_inner_smul_left,real_inner_smul_right]
  rw [← mul_assoc,← pow_two,inv_pow,inv_mul_eq_div]

theorem inner_speed (ha : 0 < a) (x : s.V) (y : Velocity v L) :
    ⟪embed s pl a x,y⟫ = ⟪displacement s pl x,a • y⟫ / a^2 := by
  change ⟪a⁻¹ • displacement s pl x,y⟫ = _
  rw [real_inner_smul_left,real_inner_smul_right]
  field_simp

private theorem pol (x y d : ℝ) : (x/d - y/d)/4 = ((x-y)/4)/d := by ring

theorem weak_scale (ha : 0 < a) (x : s.V) (y : Velocity v L)
    (f : ℝ → s.V) (g : ℝ → Velocity v L) :
    Weak s pl a x y f g ↔ Dilated.Weak s pl x (a • y) f (fun t => a • g t) := by
  constructor
  · intro h
    refine ⟨h.u_zero,by rw [h.w_zero],h.cu,h.cw.const_smul a,?_,?_⟩
    · intro w t
      have H := h.du w t
      simp only [inner_embed] at H
      simpa only [inner_speed pl ha,divided ha] using H
    intro w t
    simpa only [inner_speed pl ha,form,pol,divided ha] using h.dw w t
  intro h
  refine ⟨h.u_zero,smul_right_injective _ ha.ne' h.w_zero,h.cu,?_,?_,?_⟩
  · have d : Continuous (fun t => a⁻¹ • a • g t) := h.cw.const_smul a⁻¹
    simpa only [inv_smul_smul₀ ha.ne'] using d
  · intro w t
    simp only [inner_embed]
    simpa only [inner_speed pl ha,divided ha] using h.du w t
  intro w t
  simpa only [inner_speed pl ha,form,pol,divided ha] using h.dw w t

end Physical
end Dilated
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
