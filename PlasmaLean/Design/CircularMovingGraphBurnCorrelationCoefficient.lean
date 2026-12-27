/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnCorrelationSmooth
public import PlasmaLean.Design.CircularMovingGraphBurnCalibrateSmooth

/-! # Gaussian correlation under independent rotations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace



theorem projection_coefficient {T : ℝ} {k : ℝ → ℝ}
    (hT : T ∈ Icc 15 15.01) (pos : ∀ y, 0 ≤ k y)
    (cf : Continuous (fun x => k (energyAt T x))) (kf : HasCompactSupport (fun x => k (energyAt T x)))
    (ev : average T (fun E => k E * E) ≤ average T k * 48.5) :
    ∃ d : ℝ, (∫ x, k (energyAt T x) * centeredRadius x ∂standard) = d*(3/2) ∧
      (3/2)*d^2 ≤ (26*average T k)^2/337.5 := by
  let f := fun x => k (energyAt T x)
  let m := average T k
  let i := ∫ x, f x * centeredRadius x ∂standard
  have fi : Integrable f standard := cf.integrable_of_hasCompactSupport kf
  have fq : Integrable (fun x => f x * centeredRadius x) standard :=
    (cf.mul (show Continuous centeredRadius by unfold centeredRadius; fun_prop)).integrable_of_hasCompactSupport
      (kf.mul_right)
  have pm : 0 ≤ m := by
    unfold m; rw [← energy_law]; exact integral_nonneg fun x => pos _
  have pT : 0 < T := by linarith [hT.1]
  have lb : 0 ≤ average T (fun E => k E * E) := by
    rw [← energy_law]
    exact integral_nonneg fun x => mul_nonneg (pos _) (by unfold energyAt; positivity)
  have eq : average T (fun E => k E * E) = T*(i+3/2*m) := by
    have e (x : Space) : k (energyAt T x) * energyAt T x =
        T*(f x * centeredRadius x + 3/2*f x) := by
      unfold f centeredRadius energyAt; ring
    rw [← energy_law]
    simp_rw [e,integral_const_mul,integral_add fq (fi.const_mul _)]
    rw [integral_const_mul]
    exact congrArg (fun r => T*(i+3/2*r)) (energy_law T k)
  have lo : 0 ≤ i+3/2*m := nonneg_of_mul_nonneg_right (eq ▸ lb) pT
  have up : 15*(i+3/2*m) ≤ m*48.5 :=
    (mul_le_mul_of_nonneg_right hT.1 lo).trans (eq ▸ ev)
  refine ⟨i/(3/2),by unfold i f; ring,?_⟩
  change (3/2)*(i/(3/2))^2 ≤ (26*m)^2/337.5
  have bound := mul_nonneg (show 0 ≤ 26*m - 15*i by linarith)
    (show 0 ≤ 26*m+15*i by linarith)
  norm_num at bound ⊢
  linarith

theorem share_powers {a b : ℝ} (u : a+b=1) (ha : a ∈ Icc 0.599 0.601) :
    a^2+b^2 ≤ 0.522 ∧ a^4+b^4 ≤ 0.16 := by
  obtain ⟨l,h⟩ := ha
  rw [show b = 1-a by linarith]
  constructor
  · nlinarith
  · linarith [pow_le_pow_left₀ (show 0 ≤ a by linarith) h 4,
      pow_le_pow_left₀ (show 0 ≤ 1-a by linarith) (show 1-a ≤ 0.401 by linarith) 4]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
