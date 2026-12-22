/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallContinuity
public import PlasmaLean.Design.CircularWallFlatStart

/-! # Canonical return hypotheses on a band of flat launches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

open Persist CoilControl

def wallWidth (b σ : ℝ) := b+6*σ+6*σ

structure WallBand (P : Angles → Angles) (α η H M ε s b σ J R d : ℝ) : Prop where
  hp : 0 < H
  pm : 2 ≤ M
  pe : 0 ≤ ε
  sm : ε ≤ 1/4
  ps : 0 < s
  us : s ≤ 1
  ls : s < b
  p : 0 < σ
  unit : σ ≤ 1
  pd : 0 < d
  cap : d ≤ 1/4
  fit : 3*d ≤ R
  eq : ∀ z : ℂ, |z.im| < wallWidth b σ+6*σ → P (z,0) = (z+2*π*α,0)
  seed : ∃ B, CanonicalData P (flatLaunch 0) (2*π*α) (wallWidth b σ+6*σ) M ε B J R
  uniform : ∀ β ∈ wallFrequencies α η H, ∀ r ∈ Icc 0 H,
    ∀ A q t E, b+6*σ ≤ t → t ≤ wallWidth b σ+6*σ →
      WallTrial P (flatLaunch r) A q (2*π*β) t (2*d) E →
      ∃ B, CanonicalData P A (2*π*β) t M ε B J R

theorem wall_divisors {α η ζ : ℝ} (pe : 0 < η) (pz : 0 < ζ) (ha : α ∈ retained ζ 3)
    {H β : ℝ} (m : β ∈ wallFrequencies α η H) :
    Irrational ((2*π*β)/(2*π)) ∧
    ∀ k : ℤ, k ≠ 0 → min η ζ/2 ≤ |(k:ℝ)|^6 * ‖divisor (2*π*β) k‖ := by
  have pm := lt_min pe pz
  have f : β ∈ retained (min η ζ) 3 := by
    rcases m with rfl|⟨m,_⟩
    · exact fun j pj k => le_trans (div_le_div_of_nonneg_right (min_le_right _ _)
        (by positivity)) (ha j pj k)
    · exact fun j pj k => le_trans (div_le_div_of_nonneg_right (min_le_left _ _)
        (by positivity)) (m j pj k)
  have e : 2*π*β/(2*π) = β := by field_simp
  exact ⟨by rw [e]; exact retained_irrational pm f,lower_six
    (by rw [e]; exact retained_mono pm f (by norm_num)) (half_pos pm)⟩

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
