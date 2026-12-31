/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTouchBoth

/-! # Localize changes of sign without causal separation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open WallBirth Bath.Burn.Retain
variable {d l : ℝ} {S : Set Space}


variable {Q E : Measure Book} {K β N : ℝ} {A U : Set Space}

variable {G : Set Book}

namespace Touch
variable {δ σ η C R : ℝ} {φ ζ : Space → ℝ} {z : Kinetic.State} {V : Set Space}

variable {u : Jet Kinetic.State} {T : Set Kinetic.State} {B n : ℝ}

variable {H : Set Book} {a b c : ℝ} {g : Kinetic.State → ℝ}
    {Z : Book}

def Near (φ ζ : Space → ℝ) (U : Set Space) (σ : ℝ) :=
  ∀ x ∈ tsupport ζ, ∀ y : Space, dist y x ≤ 2 * σ → φ y = 0 → y ∈ U

theorem Near.neg (a : Near φ ζ U σ) : Near (-φ) ζ U σ := by
  intro x h y w e
  exact a _ h _ w (neg_eq_zero.mp e)

def emergency (U : Set Space) (σ : ℝ) : Set Book := {z | seen U z} ∪ excursion σ

/-- A path which changes side near the detector hits the prescribed target
unless its displacement from its own entry exceeds the patch radius. -/
theorem Near.seen (a : Near φ ζ U σ) (q : Process D y i Q)
    (c : Continuous φ) :
    ∀ᵐ z ∂Q, φ (origin z) ≤ 0 → Touch.seen (risk φ ζ) z → z ∈ emergency U σ := by
  filter_upwards [q.histories] with z f
  rintro v ⟨t,w,k,l⟩
  by_cases e : z ∈ excursion σ
  · exact Or.inr e
  have j : particlePosition z 0 = origin z := by
    have d := f.2.1 first
    rw [instant_first] at d
    exact congrArg (fun y => y.2.1) d
  have o : (0:ℝ) ∈ I := clockZero.property
  have p : ContinuousOn (fun s => φ (particlePosition z s)) I :=
    c.comp_continuousOn f.1.snd.fst
  obtain ⟨s,g,h⟩ := isPreconnected_Icc.intermediate_value o w p
    (show (0:ℝ) ∈ Icc (φ (particlePosition z 0)) (φ (particlePosition z t)) from
      ⟨j.symm ▸ v,l.le⟩)
  have bound (s) (g : s ∈ I) : dist (particlePosition z s) (origin z) < σ :=
    not_le.mp fun b => e ⟨s,g,b⟩
  refine Or.inl ⟨s,g,a _ k _ ?_ h⟩
  change dist (particlePosition z s) (particlePosition z t) ≤ _
  refine (dist_triangle_right _ _ (origin z)).trans ?_
  exact (add_le_add (bound s g).le (bound t w).le).trans_eq (two_mul σ).symm

theorem trace_meas (h : Continuous φ) (ζ : Space → ℝ) (δ : ℝ) :
    MeasurableSet (trace φ ζ δ) :=
  (isClosed_tsupport _).measurableSet.inter (measurableSet_le h.abs.measurable measurable_const)

theorem risk_meas (h : Continuous φ) (ζ : Space → ℝ) :
    MeasurableSet (risk φ ζ) :=
  (isClosed_tsupport _).measurableSet.inter (measurableSet_lt measurable_const h.measurable)

theorem trace_neg (φ ζ : Space → ℝ) (δ : ℝ) :
    trace (-φ) ζ δ = trace φ ζ δ := by
  simp [trace]

end Touch
end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
