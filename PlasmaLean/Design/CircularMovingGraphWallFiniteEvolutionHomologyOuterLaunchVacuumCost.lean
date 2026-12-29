/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSurface

/-! # A fixed vacuum cost controls all lifts of one prescribed normal velocity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


def vacuumCost (Ψ : Space ≃ₜ Space) (o : CurvedFace) (v : TraceVacuum l j A M G F)
    (H : Space → Space) (W : Set Space) (g : Plane → ℝ) (T : Space → Space) :=
  Load.energy (W \ core v.S v.w) T +
    Load.potential (normalJump (Forms.torusMap v.S v.w) (movedNormal Ψ o)
      v.G (H+v.correction.Y)) g

theorem plasma_test (c : ContDiff ℝ 1 V) (i o : CurvedFace) (Ψ : Space ≃ₜ Space) :
    PlasmaMotion i o Ψ (trace Ψ i V) (trace Ψ o V) V V :=
  ⟨c,c,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem positive_budget (Ψ : Space ≃ₜ Space) (o : CurvedFace) (V : Space → Space) :
    0 ≤ budget Ψ o V := by
  apply integral_nonneg
  intro z
  change 0 ≤ o.area z * trace Ψ o V z * trace Ψ o V z
  rw [mul_assoc,← sq]
  exact mul_nonneg (jac_positive o.toClockFace z).le (sq_nonneg _)

theorem positive_total (v : TraceVacuum l j A M G F) (V Z : Space → Space) (W : Set Space) :
    0 ≤ wallMagnetic v W V V Z :=
  add_nonneg (add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)) (integral_nonneg fun _ => sq_nonneg _)

include u

theorem plasma_floor (pm : 0 < μ) (c : ContDiff ℝ 1 V)
    {T : ShellL2 (W \ core v.S v.w)} (d : WallResponse v H W (trace Ψ o V) T) :
    budget Ψ o V + budget Ψ i V + wallMagnetic v W V V T / 2 ≤
      innerEnergy Ψ i v V + vacuumCost Ψ o v H W (trace Ψ o V) T := by
  have r := ((u.stable _ _ _ _ (plasma_test c i o Ψ)).2 T d 0 le_rfl).2.1
  dsimp only [wallQuadratic] at r
  have a := mul_le_mul_of_nonneg_left (le_of_add_le_add_right r) pm.le
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ pm.ne',one_mul,one_mul] at a
  unfold innerEnergy innerTerm vacuumCost budget wallMagnetic
  unfold wallMagnetic at a
  linarith only [a]

theorem response_floor_compact (pm : 0 < μ) (pq : q ≤ p) (b : ContDiff ℝ 1 X)
    (c : ContDiff ℝ 2 V) (k : HasCompactSupport V)
    {T : ShellL2 (W \ core v.S v.w)} (d : WallResponse v H W (trace Ψ o V) T)
    (γ : ℝ) :
    budget Ψ o V + surfaceRate Ψ o v.G X (trace Ψ o V) (μ*q) γ -
      vacuumCost Ψ o v H W (trace Ψ o V) T ≤ response Ψ o v X V μ p q γ := by
  have e := plasma_floor u pm (c.of_le (by norm_num)) d
  have f := positive_budget Ψ i V
  have j := positive_total v V T W
  have r : 0 ≤ (4/3)*(μ*(p-q))*(∫ x in core v.R v.z, fieldDiv V x ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg pm.le (sub_nonneg.mpr pq)))
      (integral_nonneg fun _ => sq_nonneg _)
  rw [response_form u b c k]
  linarith only [e,f,j,r]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
