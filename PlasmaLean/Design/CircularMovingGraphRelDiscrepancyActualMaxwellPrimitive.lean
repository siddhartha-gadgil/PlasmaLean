/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActualMaxwellConservation

/-! # Backward scalar primitives for the Gauss tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open MaxwellGroup MaxwellGroup.Kirchhoff
open Sample Transport
open scoped RealInnerProductSpace ContDiff ENNReal

variable {D : Set Space} {t : ℝ} {φ : ℝ × Space → ℝ}

def backwards (t : ℝ) (φ : ℝ × Space → ℝ) (z : ℝ × Space) := ∫ u in t..z.1, φ (u,z.2)

theorem backwards_smooth (t : ℝ) (c : ContDiff ℝ ∞ φ) :
    ContDiff ℝ 2 (backwards t φ) := by
  have h : ContDiff ℝ (↑(2:ℕ∞)) (Function.uncurry (fun x : Space => fun u : ℝ => φ (u,x))) :=
    (c.of_le (by simp)).comp₂ contDiff_snd contDiff_fst
  exact (intervalIntegral.contDiff_parametric_primitive_of_contDiff
    (f := fun x : Space => fun u : ℝ => φ (u,x)) h t).comp₂ contDiff_snd contDiff_fst

theorem backwards_deriv (t : ℝ) (c : Continuous φ) (s : ℝ) (x : Space) :
    HasDerivAt (fun r => backwards t φ (r,x)) (φ (s,x)) s := by
  have m : Continuous (fun y => φ (y,x)) := c.comp₂ continuous_id continuous_const
  exact intervalIntegral.integral_hasDerivAt_right (m.intervalIntegrable t s)
    m.stronglyMeasurable.stronglyMeasurableAtFilter m.continuousAt

theorem backwards_off (m : Compact t D φ) {s : ℝ} (hs : s ∈ Icc 0 t) {x : Space} (hx : x ∉ D) :
    backwards t φ (s,x) = 0 := by
  have g : EqOn (fun u => φ (u,x)) (fun _ => (0:ℝ)) (uIcc t s) := by
    rw [uIcc_of_ge hs.2]
    intro a ha
    exact image_eq_zero_of_notMem_tsupport (m.support a ⟨hs.1.trans ha.1,ha.2⟩ x hx)
  exact (intervalIntegral.integral_congr g).trans (by simp)

/-- A compact terminal-zero primitive. Its time derivative is prescribed
on every complete spatial slice, even at the two time faces. -/
theorem primitive (k : IsCompact D) (m : Compact t D φ) :
    ∃ ψ : ℝ × Space → ℝ, ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧
      (∀ x, ψ (t,x) = 0) ∧ (∀ s ∈ Icc 0 t, ∀ x ∉ D, ψ (s,x) = 0) ∧
      ∀ s ∈ Icc 0 t, ∀ x, dt ψ (s,x) = φ (s,x) := by
  obtain ⟨ζ,c,l,h⟩ := spacetime_plateau t k
  have y := c.mul (backwards_smooth t m.smooth)
  refine ⟨ζ * backwards t φ,y,l.mul_right,fun x => by simp [backwards],?_,?_⟩
  · intro s hs x hx
    rw [Pi.mul_apply,backwards_off m hs hx,mul_zero]
  intro s hs x
  have p := time_deriv (y.of_le (show (1:ℕ∞ω) ≤ 2 by norm_num)) s x
  have q := (time_deriv (c.of_le (show (1:ℕ∞ω) ≤ 2 by norm_num)) s x).mul
    (backwards_deriv t m.smooth.continuous s x)
  refine p.unique (q.congr_deriv ?_)
  by_cases hx : x ∈ D
  · have e := h (s,x) ⟨hs,hx⟩
    rw [dt,e.fderiv_eq,e.self_of_nhds,fderiv_const_apply]
    simp
  rw [backwards_off m hs hx,image_eq_zero_of_notMem_tsupport (m.support s hs x hx)]
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
