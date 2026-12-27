/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKinetic

/-! # Product tests for local three-dimensional kinetic limits -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open Kernel.Local.Reaction Planar
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

variable {T e L b : ℝ} {d : Calibrated} {P : Parameters} {ν : Fin 6 → Space → ℝ}
    {E B : ℝ × Space → Space} {u₀ : Space → Cell} {g : Fin 6 → Spacetime → Space → ℝ}
    {ψ : ℝ × Space → ℝ} {f : Species.Momentum → ℝ}

theorem Balance3.replace {k₁ k₂ s₁ s₂ : ℝ × Space → ℝ} {i₁ i₂ : Space → ℝ}
    (a : Balance3 T k₁ i₁ s₁) (k : k₁ =ᵐ[strip T] k₂) (i : i₁ =ᵐ[volume] i₂)
    (s : s₁ =ᵐ[strip T] s₂) : Balance3 T k₂ i₂ s₂ := by
  refine ⟨a.kinetic.congr k,a.initial.congr i,a.source.congr s,?_⟩
  rw [← integral_congr_ae k,← integral_congr_ae i,← integral_congr_ae s,a.eq]

theorem zero_integral (f : Species.Momentum → ℝ) : integralTest f 0 = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with z hz
  rw [hz,Pi.zero_apply,zero_mul]

open Rel.Transfer in
theorem zero_rawMoment (f : Species.Momentum → ℝ) : Kinetic.sourceMoment d P f 0 = 0 := by
  have j : rawCount (0 : Cell) 2 = 0 := by
    apply integral_eq_zero_of_ae
    exact species_ae (Lp.coeFn_zero ℝ 1 Species.μ) _
  have e : rawGate d 0 = 0 := by
    unfold rawGate
    simp only [j,Real.smoothTransition.zero_of_nonpos
      (show ((0:ℝ)-0.6)*(0.15)⁻¹ ≤ 0 by norm_num),mul_zero,zero_mul]
  simp [Kinetic.sourceMoment,rawLaw,e]

theorem transport3_off {z : ℝ × Space} {u : Cell} (h : ψ =ᶠ[𝓝 z] 0) :
    transport3 f e (E z) (B z) ν u ψ z = 0 := by
  have a : fderiv ℝ ψ z = 0 := by rw [h.fderiv_eq]; simp
  simp [transport3,a,h.eq_of_nhds,integralTest]

theorem lateral_off (l : ∀ z, ψ z ≠ 0 → ‖lateral z.2‖ ≤ 1)
    {z : ℝ × Space} (h : ¬ ‖lateral z.2‖ ≤ 1) :
    ψ =ᶠ[𝓝 z] 0 := by
  have a : Continuous lateral := (WithLp.prodContinuousLinearEquiv 2 ℝ Cone.Tangent ℝ).continuous.fst.comp
    Lateral.split.continuous
  filter_upwards [((a.comp continuous_snd).norm.continuousAt.eventually
    (lt_mem_nhds (lt_of_not_ge h)))] with w hw
  exact not_ne_iff.mp fun y => not_lt.mpr (l w y) hw

theorem cylinder_cutoff (p : 2 < b) (c : ContDiff ℝ 1 ψ) (k : HasCompactSupport ψ)
    (endp : ∀ x, ψ (T,x) = 0) :
    ∃ φ : ℝ × Space → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
      (∀ x, φ (T,x) = 0) ∧ (∀ z, φ z ≠ 0 → ‖z.2‖ < b - 1/4) ∧
      (∀ z, Cylinder b z.2 → φ =ᶠ[𝓝 z] ψ) ∧
      (∀ z, ψ =ᶠ[𝓝 z] 0 → φ =ᶠ[𝓝 z] 0) := by
  let r : ContDiffBump (0:Space) := ⟨b-1/2,b-1/4,by linarith,by linarith⟩
  refine ⟨fun z => r z.2 * ψ z, (r.contDiff.comp contDiff_snd).mul c,
    k.mul_left, fun x => by simp [endp],?_,?_,?_⟩
  · intro z hz
    exact mem_ball_zero_iff.mp (show z.2 ∈ ball 0 r.rOut by
      rw [← r.support_eq]
      exact left_ne_zero_of_mul hz)
  · intro z hz
    have a : z.2 ∈ ball (0:Space) r.rIn :=
      mem_ball_zero_iff.mpr ((cylinder_norm hz).trans_lt (show b-1 < b-1/2 by linarith))
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds a)] with y hy
    rw [r.one_of_mem_closedBall (ball_subset_closedBall hy),one_mul]
  intro z hz
  filter_upwards [hz] with y hy
  rw [hy,Pi.zero_apply,mul_zero]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
