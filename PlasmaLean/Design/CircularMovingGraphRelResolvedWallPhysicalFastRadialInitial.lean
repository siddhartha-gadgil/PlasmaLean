/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRadialResidual

/-! # Initial error from the cell diameter and collar volume -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular


open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction (Parameters)
open Pulse.Exterior

variable {s : Finset Space} {U E : Set Space} {d : ℝ} {g : Space → Space → ℝ}
    {a : Preparation} {sensor : Sensors} {P : Parameters} {T L : ℝ}
    {Y : Space → Pulse.Exterior.Profile} {V : Space → ℝ → Cell}

/-- Spatial uniform continuity, the momentum cap and the launch support. -/
structure Datum (Z : Phase → ℝ) (U : Set Space) (R B : ℝ) : Prop where
  cont : Continuous Z
  bound : ∀ z, |Z z| ≤ B
  support : ∀ z, Z z ≠ 0 → z.1 ∈ U ∧ ‖z.2.2‖ ≤ R
  near : ∀ u > (0:ℝ), ∃ d > (0:ℝ), ∀ z j : Space, z ∈ ball j d →
    ∀ y : Species.Momentum, |Z (z,y) - Z (j,y)| ≤ u

variable {Z : Phase → ℝ} {R B : ℝ}

theorem Patches.initial (h : Patches s U d E g)
    (r : ∀ j, ReferenceCell a sensor P T L (Y j) (V j))
    (w : ∀ z ∈ U, ∃ j ∈ s, z ∈ ball j d)
    (f : Datum Z U R B) (i : ∀ z y, value (Y z) 0 y = Z (z,y))
    {u η : ℝ} (near : ∀ z j : Space, z ∈ ball j d →
      ∀ y : Species.Momentum, |Z (z,y) - Z (j,y)| ≤ u)
    (p : 0 ≤ η) (m : MeasurableSet E) (n : volume E ≠ ⊤) (aU : MeasurableSet U)
    (bU : volume U ≠ ⊤)
    (u₀ : volume.real U * mass R * u^2 ≤ (η/2)^2)
    (j₀ : volume.real E * mass R * (B+B)^2 ≤ (η/2)^2) :
    Bound (eval (mix s g Y) 0 - Z) η := by
  let X := eval (mix s g Y) 0
  have cm := ((h.trial r).test.eval_cont 0).sub f.cont
  have ae : MeasurableSet (onException E) := measurable_fst m
  have active (z : Phase) (e : X z ≠ 0) : ∃ j ∈ s, g j z.1 ≠ 0 ∧
      X z = g j z.1 * Z (j,z.2) := by
    obtain ⟨j,m,n⟩ : ∃ j ∈ s, g j z.1 ≠ 0 := by
      by_contra! l
      exact e (mix_zero l Y _ _ _)
    exact ⟨j,m,n,(h.single Y m n z.2.1 0 z.2.2).trans (congrArg (g j z.1 * ·) (i j z.2))⟩

  have cap (z : Phase) (q : (X - Z) z ≠ 0) : z.1 ∈ U ∧ ‖z.2.2‖ ≤ R := by
    by_cases k : Z z = 0
    · have l : X z ≠ 0 := by simpa only [Pi.sub_apply,k,sub_zero] using q
      obtain ⟨j,m,t,b⟩ := active z l
      exact ⟨(h.inside j m (subset_tsupport _ t)).1,
        (f.support (j,z.2) (right_ne_zero_of_mul (b ▸ l))).2⟩
    exact f.support z k
  have good : Bound ((onException E)ᶜ.indicator (X-Z)) (η/2) := by
    refine box_bound aU bU (cm.aestronglyMeasurable.indicator ae.compl) (by positivity) ?_ u₀
    intro z k
    have b : z ∈ (onException E)ᶜ := by_contra fun a => k (indicator_of_notMem a _)
    rw [indicator_of_mem b] at k ⊢
    obtain ⟨l,t⟩ := cap z k
    obtain ⟨j,m,o⟩ := h.plateau z.1 l b (w _ l)
    have nz := ne_of_eq_of_ne o one_ne_zero
    refine ⟨l,t,?_⟩
    have eq : X z = Z (j,z.2) := by
      change mix s g Y z.2.1 (0,z.1,z.2.2) = _
      rw [h.single Y m nz,o,one_mul]
      exact i j z.2
    rw [Pi.sub_apply,eq,abs_sub_comm]
    exact near _ _ (h.inside j m (subset_tsupport _ nz)).2 _
  have bad : Bound ((onException E).indicator (X-Z)) (η/2) := by
    refine box_bound m n (cm.aestronglyMeasurable.indicator ae) (by positivity) ?_ j₀
    intro z k
    have b : z ∈ onException E := by_contra fun a => k (indicator_of_notMem a _)
    rw [indicator_of_mem b] at k ⊢
    refine ⟨b,(cap z k).2,(abs_sub _ _).trans (add_le_add ?_ (f.bound z))⟩
    by_cases l : X z = 0
    · rw [l,abs_zero]
      exact (abs_nonneg _).trans (f.bound z)
    obtain ⟨j,m,t,a⟩ := active z l
    rw [a,abs_mul,abs_of_nonneg (h.range j m _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h.range j m _).2).trans (f.bound _)
  refine ((good.add bad).mono (add_halves η).le).congr (Eventually.of_forall ?_)
  intro z
  change _ = (X-Z) z
  by_cases h : z ∈ onException E <;> simp [h]

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
