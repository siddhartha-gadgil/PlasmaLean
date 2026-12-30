/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRaySweep

/-! # Force and torque hypotheses for a local symmetric correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


/-- The auxiliary probability density. Positivity is unnecessary for
the exact equation. -/
structure Anchor (ψ : Space → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  compact : HasCompactSupport ψ
  unit_mass : ∫ b, ψ b = 1

def moment (f : Space → Space) (v : Space) := ∫ y, ⟪f y,v⟫ • y

/-- Symmetry of the first moment is the zero-torque condition. -/
structure Balanced (f : Space → Space) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  force : ∫ y, f y = 0
  torque : ∀ v w, ⟪moment f v,w⟫ = ⟪v,moment f w⟫

def tensor (ψ : Space → ℝ) (f : Space → Space) (v b y : Space) :=
  row ψ (f y) y b v

def potential (ψ : Space → ℝ) (f : Space → Space) (v b y : Space) :=
  scalar ψ y b * ⟪f y,v⟫

variable {ψ : Space → ℝ} {f : Space → Space}

theorem tensor_local (a : Anchor ψ) (h : Balanced f) (v : Space) :
    Localized (tensor ψ f v) := by
  refine ⟨?_, ⟨_,h.compact.isCompact,?_⟩, ⟨_,a.compact.isCompact,?_⟩⟩
  · have r := a.smooth
    have d : ContDiff ℝ ∞ (fderiv ℝ ψ) := a.smooth.fderiv_right (by simp)
    have t := h.smooth
    have l : ContDiff ℝ ∞ (fun p : Space × Space => p.2 - p.1) := contDiff_snd.sub contDiff_fst
    have G : ContDiff ℝ ∞ (fun p : Space × Space => f p.2) := t.comp contDiff_snd
    have B : ContDiff ℝ ∞ (fun p : Space × Space => fderiv ℝ ψ p.1) := d.comp contDiff_fst
    have P : ContDiff ℝ ∞ (fun p : Space × Space => ψ p.1) := r.comp contDiff_fst
    have W : ContDiff ℝ ∞ (fun p : Space × Space => weight ψ p.2 p.1) :=
      (contDiff_const.mul P).sub (B.clm_apply l)
    exact ((W.mul (l.inner ℝ contDiff_const)).smul G).add
      (((W.mul (G.inner ℝ contDiff_const)).add
        ((B.clm_apply G).mul (l.inner ℝ contDiff_const))).smul l)
  · intro b y hy
    simp [tensor,row,pair,image_eq_zero_of_notMem_tsupport hy]
  · intro b y hb
    simp [tensor,row,pair,weight,image_eq_zero_of_notMem_tsupport hb,
      fderiv_of_notMem_tsupport ℝ hb]

theorem potential_local (a : Anchor ψ) (h : Balanced f) (v : Space) :
    Localized (potential ψ f v) := by
  refine ⟨?_, ⟨_,h.compact.isCompact,?_⟩, ⟨_,a.compact.isCompact,?_⟩⟩
  · have r := a.smooth
    have d : ContDiff ℝ ∞ (fderiv ℝ ψ) := a.smooth.fderiv_right (by simp)
    have t := h.smooth
    have l : ContDiff ℝ ∞ (fun p : Space × Space => p.2 - p.1) := contDiff_snd.sub contDiff_fst
    have G : ContDiff ℝ ∞ (fun p : Space × Space => f p.2) := t.comp contDiff_snd
    have B : ContDiff ℝ ∞ (fun p : Space × Space => fderiv ℝ ψ p.1) := d.comp contDiff_fst
    have P : ContDiff ℝ ∞ (fun p : Space × Space => ψ p.1) := r.comp contDiff_fst
    exact ((B.clm_apply l).sub (contDiff_const.mul P)).mul (G.inner ℝ contDiff_const)
  · intro b y hy
    simp [potential,image_eq_zero_of_notMem_tsupport hy]
  · intro b y hb
    simp [potential,scalar,image_eq_zero_of_notMem_tsupport hb,
      fderiv_of_notMem_tsupport ℝ hb]

theorem tensor_paired (a : Anchor ψ) (f : Space → Space) (v : Space) :
    Paired (tensor ψ f v) (potential ψ f v) := by
  intro y b
  have d := (smooth_scalar a.smooth y).differentiable (by simp) b
  unfold tensor potential
  rw [row_div a.smooth, (d.hasFDerivAt.mul_const ⟪f y,v⟫).fderiv]
  simp
  ring

theorem Balanced.integrable (h : Balanced f) :
    Integrable f :=
  h.smooth.continuous.integrable_of_hasCompactSupport h.compact

theorem Balanced.moment_integrable (h : Balanced f) (v : Space) :
    Integrable (fun y => ⟪f y,v⟫ • y) := by
  have k : Continuous (fun y => ⟪f y,v⟫) := h.smooth.continuous.inner continuous_const
  refine (k.smul continuous_id).integrable_of_hasCompactSupport ?_
  exact hasCompactSupport_of_vanish h.compact.isCompact fun y hy => by
    simp [image_eq_zero_of_notMem_tsupport hy]

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
