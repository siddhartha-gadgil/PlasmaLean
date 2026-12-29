/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftUniformSolution
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftDevice

/-! # Kinetic energy bounds over a common interface lifetime -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum Interior
namespace Drift

variable {φ : Space → ℝ} {c : Space} {P : ℝ → Space ≃ₜ Space} {t : ℝ}
    {D E : Set Space} {μ p ρ γ : ℝ} {B V X Z : Space → Space}

variable {T r : ℝ}

theorem constant_speed (pt : 0 < T) (d : Cut φ D E) (h : ∀ s ∈ Icc 0 T, Slice φ c P s)
    (a : t ∈ Icc 0 T) {x : Space} (k : x ∈ D) : Material.velocity P t x = c := by
  have e : φ x = 1 := d.core (subset_closure k)
  have y (s) (b : s ∈ Icc 0 T) : P s x = x + s • c :=
    ((h s b).high x (by rw [e]; norm_num)).1
  have z : HasDerivAt (fun s : ℝ => x + s • c) c t := by
    simpa using ((hasDerivAt_id' t).smul_const c).const_add x
  have w := z.hasDerivWithinAt (s:=Icc 0 T) |>.congr y (y t a)
  have u := uniqueDiffOn_Icc pt t a
  exact ((rate_R (h t a).regular t x).hasDerivWithinAt.derivWithin u).symm.trans (w.derivWithin u)

theorem core_energy (pt : 0 < T) (d : Cut φ D E) (h : ∀ s ∈ Icc 0 T, Slice φ c P s)
    (a : t ∈ Icc 0 T) (m : MeasurableSet D) (μ ρ : ℝ) :
    kinetic D P μ ρ t = volume.real D * (μ*ρ) * ‖c‖^2 := by
  rw [kinetic,mul_assoc,← smul_eq_mul (volume.real D),← setIntegral_const]
  apply setIntegral_congr_fun m
  intro x k
  exact congrArg (fun v => μ*ρ*‖v‖^2) (constant_speed pt d h a k)

theorem kinetic_cap (g : Regular P) (k : IsCompact (closure D)) (pm : 0 < μ) (pr : 0 < ρ)
    (h : ∀ x, ‖Material.velocity P t x‖ < r) :
    kinetic D P μ ρ t ≤ volume.real D * (μ*ρ) * r^2 := by
  have v : volume D < ⊤ := (measure_mono subset_closure).trans_lt k.measure_lt_top
  rw [kinetic,mul_assoc,← smul_eq_mul (volume.real D),← setIntegral_const]
  refine integral_mono (kinetic_integrable k g μ ρ t) (integrableOn_const v.ne) (fun x => ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h x).le _) (mul_pos pm pr).le

end Drift
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
