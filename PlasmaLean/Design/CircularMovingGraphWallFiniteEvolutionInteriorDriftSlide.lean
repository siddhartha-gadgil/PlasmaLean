/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftReverse

/-! # A Galilean translation solves the local comparison problem -/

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

namespace Drift

open Hyperbolic Interior

variable {φ : Space → ℝ} {Ω K S : Set Space} {B : Space → Space} {μ p ρ γ : ℝ}
    {c x : Space} {t T τ : ℝ} {u : ℝ → Profile MHD.Index} {χ : Space → ℝ}

open Interior.MHD

def offset (c : Space) : (ℝ × Space) →L[ℝ] Space :=
  ContinuousLinearMap.snd ℝ ℝ Space - (ContinuousLinearMap.fst ℝ ℝ Space).smulRight c

/-- The flow is constant. The background field travels at its speed. -/
def slide (c : Space) (B : Space → Space) (t : ℝ) : Profile Index :=
  fun x => pack 1 c (B (x - t • c))

theorem slide_regular (b : ContDiffAt ℝ 2 B (x - t • c)) :
    ContDiffAt ℝ 2 (Function.uncurry (slide c B)) (t,x) := by
  change ContDiffAt ℝ 2 (MHD.launch (fun _ => c) B ∘ offset c) (t,x)
  exact (launch_regular (V := fun _ => c) contDiffAt_const b).comp (t,x)
    (offset c).contDiff.contDiffAt

theorem shifted_D (b : ContDiffAt ℝ 2 B (x - t • c)) :
    fderiv ℝ (fun y => B (y - t • c)) x = fderiv ℝ B (x - t • c) := by
  have h := (b.differentiableAt (by norm_num)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const (t • c))
  exact h.fderiv

theorem slide_rate (b : ContDiffAt ℝ 2 B (x - t • c)) :
    jet (slide c B) t x (1,c) = 0 := by
  have d := (launch_regular (V := fun _ => c) contDiffAt_const b).differentiableAt (by norm_num)
  change fderiv ℝ (MHD.launch (fun _ => c) B ∘ offset c) (t,x) (1,c) = 0
  rw [fderiv_comp (t,x) (f := offset c) d (offset c).differentiableAt,(offset c).hasFDerivAt.fderiv]
  simp [offset]

theorem slide_contract (b : ContDiffAt ℝ 2 B (x - t • c)) (d : fieldCurl B (x - t • c) = 0)
    (μ p γ : ℝ) (i : Index) :
    contract μ p γ (slide c B t x) (jet (slide c B) t x) i = 0 := by
  have h := slide_regular b
  have a : MHD.trace (jet (slide c B) t x) = 0 := by
    rw [MHD.trace_eq h]
    change fieldDiv (fun _ => c) x = 0
    simp [fieldDiv,divOp]
  rcases i with y | j | j
  · cases y
    change contract μ p γ _ _ den = 0
    rw [density_row,a,mul_zero]
  · change contract μ p γ _ _ (vel j) = 0
    rw [← force_contract h (by norm_num [slide,den,pack])]
    have r : fieldCurl (fun y => B (y - t • c)) x = 0 := by
      rw [fieldCurl,shifted_D b]
      exact d
    exact congrArg (fun w : Space => w j) (quiet_force r μ p γ t)
  change contract μ p γ _ _ (mag j) = 0
  rw [induction_row,a,zero_mul,sub_zero,← space_read h vel]
  change fderiv ℝ (fun _ : Space => c) x _ j = 0
  simp

theorem slide_at (m : χ x = 1) (b : ContDiffAt ℝ 2 B (x - t • c))
    (d : fieldCurl B (x - t • c) = 0) (μ p ρ γ : ℝ) :
    Cone.At (matrix μ p ρ γ χ) (Function.uncurry (slide c B)) (t,x) := by
  intro i
  change jet (slide c B) t x (1,0) i =
    ∑ a, ∑ j, matrix μ p ρ γ χ a i j x (slide c B t x) * column (jet (slide c B) t x) a j
  rw [row μ p ρ γ χ x m,slide_contract b d,zero_div,zero_sub]
  have z := slide_rate b
  rw [show ((1,c) : ℝ × Space) = (1,0) + (0,c) by simp,map_add] at z
  exact congrFun (eq_neg_of_add_eq_zero_left z) i

end Drift

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
