/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRotationInverse

/-! # Algebra of bounded periodic holomorphic functions on a strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open CircleEquation Real

namespace Band

variable {b A B u M : ℝ} {f v : ℂ → ℂ}

theorem add (h : Band b A f) (g : Band b B v) : Band b (A+B) (fun z => f z + v z) where
  hol z hz := (h.hol z hz).add (g.hol z hz)
  bound z hz := (norm_add_le _ _).trans (add_le_add (h.bound z hz) (g.bound z hz))
  per z := by rw [h.per z,g.per z]

theorem mul (h : Band b A f) (g : Band b B v) : Band b (A*B) (fun z => f z * v z) where
  hol z hz := (h.hol z hz).mul (g.hol z hz)
  bound z hz := by
    rw [norm_mul]
    exact mul_le_mul (h.bound z hz) (g.bound z hz) (norm_nonneg _) ((norm_nonneg _).trans (h.bound z hz))
  per z := by rw [h.per z,g.per z]

theorem const (b : ℝ) (c : ℂ) : Band b ‖c‖ (fun _ => c) where
  hol _ _ := differentiableAt_const _
  bound _ _ := le_rfl
  per _ := rfl

theorem restrict (h : Band b A f) (le : u ≤ b) : Band u A f where
  hol z hz := h.hol z (hz.trans_le le)
  bound z hz := h.bound z (hz.trans_le le)
  per := h.per

theorem enlarge (h : Band b A f) (le : A ≤ M) : Band b M f where
  hol := h.hol
  bound z hz := (h.bound z hz).trans le
  per := h.per

end Band
end PlasmaLean.Circular.Construction.Flow.RotationSeries
