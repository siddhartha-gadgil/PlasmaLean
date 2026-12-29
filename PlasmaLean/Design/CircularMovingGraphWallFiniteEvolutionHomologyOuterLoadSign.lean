/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterMean

/-! # The sign of the local pressure discrepancy -/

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

namespace Affine

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


theorem load_antitone {x y : ℝ} (h : 0 < x) (e : x ≤ y)
    (b : Space) (pr : 0 < r) (g : 0 ≤ γ) (p₀ : 0 ≤ p) :
    load r y b p γ ≤ load r x b p γ := by
  unfold load
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply add_le_add _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h e
    (neg_nonpos.mpr g)) p₀)
  have i := mul_le_mul_of_nonneg_right (inv_anti₀ h e) pr.le
  have j := h.trans_le e
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) i 2) (sq_nonneg _)) (by norm_num)

theorem stretch_sign {x y a : ℝ} (i : 0 < x) (j : 0 < y)
    (z : Space) (pr : 0 < r) (g : 0 ≤ γ) (p₀ : 0 ≤ p)
    (h : 0 < (load r x z p γ - load r y z p γ) * a) :
    0 < (y-x) * a := by
  rcases lt_trichotomy 0 a with k|k|k
  · have b := sub_pos.mp (pos_of_mul_pos_left h k.le)
    exact mul_pos (sub_pos.mpr (not_le.mp fun e => b.not_ge
      (load_antitone j e z pr g p₀))) k
  · simp [← k] at h
  have b := sub_neg.mp (neg_of_mul_pos_left h k.le)
  exact mul_pos_of_neg_of_neg (sub_neg.mpr (not_le.mp fun e => b.not_ge
    (load_antitone i e z pr g p₀))) k

include u in
theorem pointwise (pm : 0 ≤ μ) (p₀ : 0 ≤ q)
    (w : Solution v H W μ p q ρ σ γ m I) (hs : s ∈ I) (pr : 0 < 1+d.1)
    (b : 0 < t * supply Ψ o v μ q γ m s d) :
    ∃ y, let x := Forms.torusMap v.S v.w y
         0 < (Material.J m.shell s x - (1+d.1)^3) *
           (t * ⟪Material.velocity m.shell s x,movedNormal Ψ o y⟫) := by
  rw [supply,transfer,← integral_const_mul] at b
  by_contra h
  apply b.not_ge
  apply integral_nonpos
  intro y
  change t * (mismatch _ _ _ _ _ _ _ _ y * areaRate _ _ _ y) ≤ 0
  by_contra! c
  apply h
  refine ⟨y,?_⟩
  rw [mismatch,tractionLoad,areaRate,u.last] at c
  apply stretch_sign (pow_pos pr 3) (shell_positive u w.motion hs y)
    (v.G (Forms.torusMap v.S v.w y)) pr (zero_le_one.trans w.adiabatic.le) (mul_nonneg pm p₀)
  apply pos_of_mul_pos_right _ (u.reg.area_pos o y).le
  convert c using 1
  ring

end Affine

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
