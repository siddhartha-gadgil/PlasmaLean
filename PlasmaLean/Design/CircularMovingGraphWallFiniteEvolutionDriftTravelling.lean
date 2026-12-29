/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftKinetic

/-! # Translations with a common energy floor and both marked surfaces -/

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

open Stress

variable {τ b : ℝ} (w : Device τ b) {ρ σ γ ε a S T : ℝ} {φ : Space → ℝ}
    {P : ℝ → Space ≃ₜ Space}

structure Travelling (ρ σ γ T e ε a : ℝ) (P : ℝ → Space ≃ₜ Space) : Prop where
  speed : 0 < a
  solution : Solution w.v w.H w.W pulsePermeability 512696.52288 461426.870592
    ρ σ γ (paths P) (Icc 0 T)
  energy : ∀ t ∈ Icc 0 T,
    Evolution.motionEnergy w.v pulsePermeability ρ σ (paths P) t ∈ Ico e ε
  magnetic : ∀ t ∈ Icc 0 T, MovingTransform w P a t
  density : ∀ t ∈ Icc 0 T, ∀ x ∈ closure (core w.v.R w.v.z),
    density (P t) (P t x) = 1
  translation : ∀ t ∈ Icc 0 T, ∀ x ∈ closure (core w.v.R w.v.z), P t x = x + rise (t*a)
  outside : ∀ t ∈ Icc 0 T, EqOn (P t) id (core w.v.S w.v.w)ᶜ
  distance : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
    hausdorffDist (P t '' range (torusMap w.v.R w.v.z)) (P s '' range (torusMap w.v.R w.v.z)) =
      |t-s| * ‖rise a‖
  change : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, t ≠ s →
    P t '' range (torusMap w.v.R w.v.z) ≠ P s '' range (torusMap w.v.R w.v.z) ∧
    P t '' core w.v.R w.v.z ≠ P s '' core w.v.R w.v.z

theorem travel {e : ℝ} (pa : 0 < a)
    (d : Cut φ (core w.v.R w.v.z) (core w.v.S w.v.w))
    (f : Solution w.v w.H w.W pulsePermeability 512696.52288 461426.870592 ρ σ γ
      (paths P) (Icc 0 T))
    (h : ∀ t ∈ Icc 0 T, Slice φ (rise a) P t ∧
      Evolution.motionEnergy w.v pulsePermeability ρ σ (paths P) t ∈ Ico e ε) :
    Travelling w ρ σ γ T e ε a P where
  speed := pa
  solution := f
  energy t ht := (h t ht).2
  magnetic t ht := moving_transform w (h t ht).1 d
  density t ht _ k := (h t ht).1.core_density d k
  translation t ht _ k := (h t ht).1.core_translate d k
  outside t ht _ k := (h t ht).1.still d k
  distance t ht s hs := (motion w.wall d (h t ht).1 (h s hs).1).1
  change t ht s hs := distinct w.wall d (h t ht).1 (h s hs).1 (rise_ne pa.ne')

theorem Slice.rescale {r t : ℝ} (h : Slice φ (rise a) P (r*t)) :
    Slice φ (rise (r*a)) (Evolution.dilate r P) t := by
  refine ⟨h.regular.dilate r,h.positive,h.close,?_,?_⟩
  · intro x k
    exact ⟨(h.low x k).1,by rw [acceleration_dilate,Pi.smul_apply,(h.low x k).2,smul_zero]⟩
  intro x k
  refine ⟨?_,by rw [acceleration_dilate,Pi.smul_apply,(h.high x k).2,smul_zero]⟩
  rw [Evolution.dilate,(h.high x k).1,rise_scale,rise_scale,mul_assoc,mul_left_comm]

end Drift
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
