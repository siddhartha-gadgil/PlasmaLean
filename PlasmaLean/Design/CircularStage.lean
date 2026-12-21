/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFirstStep
public import PlasmaLean.Design.CircularCutDerivative
public import PlasmaLean.Design.CircularUniformTail
public import PlasmaLean.Design.CircularTameCentered
public import PlasmaLean.Theory.Circular.CutSchedule

/-! # Bounds maintained by the smoothed circle iteration -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

open Schedule

def embed (r : ℝ) (Y : ℝ → Plane) (t : ℝ) : Plane := (t,r) + Y t

/-- Keeping high derivatives of the scaled difference as a separate
quantity avoids estimates proportional to the inverse twist scale. -/
def drift (s Ω : ℝ) (Y : ℝ → Plane) (t : ℝ) : Plane :=
  (s^2)⁻¹ • (Y (t+Ω) - Y t)

structure Stage (τ s r δ : ℝ) (E : Plane → Plane) (k : ℕ)
    (Y : ℝ → Plane) (c : ℝ) : Prop where
  smooth : ∀ n : ℕ, ContDiff ℝ n Y
  period : Function.Periodic Y (2*π)
  low : ∀ j : ℕ, j ≤ 20 → ∀ t, ‖iteratedDeriv j Y t‖ ≤ δ - 1/(k:ℝ)
  offset : |c| ≤ δ - 1/(k:ℝ)
  high : ∀ j : ℕ, ∀ t, ‖iteratedDeriv j Y t‖ ≤ (k:ℝ)^(j-12)
  scaled : ∀ j : ℕ, ∀ t, ‖iteratedDeriv j (drift s (shift τ s r) Y) t‖ ≤ (k:ℝ)^(j+2)
  residual : ∀ t, ‖defect τ s (shift τ s r) c E (embed r Y) t‖ ≤ s^2*(1/(k:ℝ)^64)

def cutoff (k : ℕ) := Nat.sqrt (k^3)

theorem cutoff_succ (k : ℕ) : (cutoff k:ℝ)+1 = nextSize k := by
  simp [nextSize,cutoff]

variable {τ s r δ c : ℝ} {E : Plane → Plane} {k : ℕ} {Y : ℝ → Plane}

theorem Stage.size (h : Stage τ s r δ E k Y c) (t : ℝ) :
    ‖Y t‖ ≤ δ - 1/(k:ℝ) := by simpa using h.low 0 (by norm_num) t

theorem Stage.action (h : Stage τ s r δ E k Y c) (hd : δ ≤ 1/2)
    (hr : r ∈ Icc 2 4) (t : ℝ) : (embed r Y t).2 ∈ Icc 1 5 := by
  have b := (norm_snd_le (Y t)).trans (h.size t)
  rw [Real.norm_eq_abs,abs_le] at b
  have p : 0 ≤ 1/(k:ℝ) := by positivity
  change r+(Y t).2 ∈ Icc 1 5
  exact ⟨by linarith [hr.1],by linarith [hr.2]⟩

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
