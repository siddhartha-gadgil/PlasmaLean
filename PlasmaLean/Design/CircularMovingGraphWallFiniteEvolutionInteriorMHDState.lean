/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorConeCollar

/-! # State coordinates and a positive continuation of density -/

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

namespace Interior.MHD

open Hyperbolic

/-- Normalized density perturbation, velocity and magnetic field. -/
abbrev Index := Unit ⊕ (Fin 3 ⊕ Fin 3)
abbrev State := Index → ℝ

def den : Index := .inl ()
def vel (i : Fin 3) : Index := .inr (.inl i)
def mag (i : Fin 3) : Index := .inr (.inr i)

def pack (r : ℝ) (U G : Space) : State
  | .inl _ => r - 1
  | .inr (.inl i) => U i
  | .inr (.inr i) => G i

def number (z : State) : ℝ := 1 + z den
def flow (z : State) : Space := WithLp.toLp 2 fun i => z (vel i)
def flux (z : State) : Space := WithLp.toLp 2 fun i => z (mag i)

@[simp] theorem number_pack (n : ℝ) (U G : Space) : number (pack n U G) = n := by
  simp [number,pack,den]

@[simp] theorem flow_pack (n : ℝ) (U G : Space) : flow (pack n U G) = U := rfl
@[simp] theorem flux_pack (n : ℝ) (U G : Space) : flux (pack n U G) = G := rfl

theorem entry_smooth (i : Index) : ContDiff ℝ ∞ (fun z : State => z i) :=
  contDiff_pi.mp contDiff_id i

theorem number_smooth : ContDiff ℝ ∞ number := contDiff_const.add (entry_smooth _)
theorem flow_smooth : ContDiff ℝ ∞ flow := (contDiff_piLp 2).mpr fun i => entry_smooth (vel i)
theorem flux_smooth : ContDiff ℝ ∞ flux := (contDiff_piLp 2).mpr fun i => entry_smooth (mag i)

/-- The coefficient continuation agrees with the physical density
near the launch and stays uniformly positive on arbitrary states. -/
def clip (z : State) : ℝ :=
  1 + smoothTransition (2 - 16 * (z den)^2) * z den

theorem clip_smooth : ContDiff ℝ ∞ clip := by
  have h := entry_smooth den
  exact contDiff_const.add (((smoothTransition.contDiff (n := ⊤)).comp
    (contDiff_const.sub (contDiff_const.mul (h.pow 2)))).mul h)

theorem clip_eq {z : State} (e : |z den| ≤ 1/4) : clip z = number z := by
  have b := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs] at b
  rw [clip,number,smoothTransition.one_of_one_le (by linarith),one_mul]

theorem clip_mem (z : State) : clip z ∈ Icc (1/2 : ℝ) 2 := by
  unfold clip
  by_cases b : |z den| ≤ 1/2
  · obtain ⟨r,s⟩ := abs_le.mp b
    have m := smoothTransition.nonneg (2 - 16 * (z den)^2)
    have n := smoothTransition.le_one (2 - 16 * (z den)^2)
    constructor <;> nlinarith
  have q := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (le_of_not_ge b) 2
  rw [sq_abs] at q
  rw [smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

theorem clip_pos (z : State) : 0 < clip z :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (clip_mem z).1

end Interior.MHD

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
