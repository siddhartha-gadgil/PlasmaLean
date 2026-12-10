/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Rigidity of finite stacks of marked vacuum shells

The same harmonic guide H crosses every interface tangentially. The second
harmonic representatives of adjacent annuli can have different traces.
Three nonconstant test moments and one mean of total pressure suffice at
each interface. The geometric rank estimates enter separately.
-/

public section
noncomputable section

namespace PlasmaLean.Equilibrium.MarkedShellRigidity

open Matrix
open scoped Matrix

/-- The field is aH+bK in a shell, with constant scalar pressure. The
central solid torus has only its guide period and so has b=0. -/
structure Region where
  a : ℝ
  b : ℝ
  pressure : ℝ

/-- Coefficients of |H|², H·K_outer, |K_outer|² in the jump, with
the inner mixed and meridional terms still to be subtracted. -/
def coefficients (l r : Region) : Fin 3 → ℝ :=
  ![r.a ^ 2 - l.a ^ 2, 2*r.a*r.b, r.b ^ 2]

/-- Test moments taken on the same physical interface. Columns of modes
use the outer auxiliary field and the mean uses normalized surface
coordinates. The inner K has its own moments. -/
structure Interface where
  modes : Matrix (Fin 3) (Fin 3) ℝ
  mean : Fin 3 → ℝ
  innerMixed : Fin 3 → ℝ
  innerSquare : Fin 3 → ℝ
  meanInnerMixed : ℝ
  meanInnerSquare : ℝ

/-- Consequences of testing constant total-pressure matching against
three zero-mean modes and against one. No sheet current is bounded. -/
def Interface.Balanced (s : Interface) (μ : ℝ) (l r : Region) : Prop :=
  s.modes *ᵥ coefficients l r =
    (fun i => 2*l.a*l.b*s.innerMixed i + l.b^2*s.innerSquare i) ∧
  2*μ*(l.pressure-r.pressure) = s.mean ⬝ᵥ coefficients l r -
    (2*l.a*l.b*s.meanInnerMixed + l.b^2*s.meanInnerSquare)

/-- A nonsingular trace test propagates the single-guide field and the
pressure. Squared strengths permit reversals and the zero guide. -/
theorem propagate (s : Interface) {μ : ℝ} (hμ : 0 < μ) (l r : Region)
    (hl : l.b = 0) (rank : IsUnit s.modes.det) (jump : s.Balanced μ l r) :
    r.b = 0 ∧ r.a^2 = l.a^2 ∧ r.pressure = l.pressure := by
  obtain ⟨modes, mean⟩ := jump
  have hz : s.modes *ᵥ coefficients l r = 0 := by
    rw [modes]
    funext i
    simp [hl]
  have hp := congrArg (fun v => s.modes⁻¹ *ᵥ v) hz
  change s.modes⁻¹ *ᵥ (s.modes *ᵥ coefficients l r) = s.modes⁻¹ *ᵥ 0 at hp
  rw [mulVec_mulVec, nonsing_inv_mul _ rank, one_mulVec, mulVec_zero] at hp
  have h2 := congrFun hp (2 : Fin 3)
  have h0 := congrFun hp (0 : Fin 3)
  change r.b^2 = 0 at h2
  change r.a^2 - l.a^2 = 0 at h0
  rw [hp] at mean
  simp [hl] at mean
  exact ⟨by nlinarith, by linarith, (sub_eq_zero.mp (mean.resolve_left hμ.ne')).symm⟩

/-- Every region of an arbitrary finite stack has the same pressure and
the same squared longitudinal strength, once each adjacent physical test
has rank three. No assumption on inner auxiliary traces or field signs. -/
theorem finite_stack {μ : ℝ} (hμ : 0 < μ) (n : ℕ) (region : ℕ → Region)
    (faces : ℕ → Interface) (core : (region 0).b = 0)
    (rank : ∀ i < n, IsUnit (faces i).modes.det)
    (jump : ∀ i < n, (faces i).Balanced μ (region i) (region (i + 1))) :
    ∀ i ≤ n, (region i).b = 0 ∧ (region i).a^2 = (region 0).a^2 ∧
      (region i).pressure = (region 0).pressure := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨core,rfl,rfl⟩
  | succ i ih =>
    intro hi
    have hlt : i < n := hi
    obtain ⟨hb,ha,hp⟩ := ih hlt.le
    obtain ⟨hb',ha',hp'⟩ := propagate (faces i) hμ _ _ hb (rank i hlt) (jump i hlt)
    exact ⟨hb',ha'.trans ha,hp'.trans hp⟩

end PlasmaLean.Equilibrium.MarkedShellRigidity
