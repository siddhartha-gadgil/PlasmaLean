/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTouchPath

/-! # Pay for visits by splitting paths at their initial side -/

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

theorem Account.pay (j : Account D y i u T V U a b c)
    (o : Cuts.Regular D) (q : Process D y i Q)
    (t : MeasurableSet T) (m : MeasurableSet V) (l : MeasurableSet U)
    (p : 0 ≤ c) (g : MeasurableSet[available clockZero] G) (h : MeasurableSet H)
    (v : ∀ᵐ z ∂Q, z ∈ G → seen U z → z ∈ H) :
    (∫ z in G, debt T V H a b c z ∂Q) ≤ 0 := by
  have := q.finite
  have w := (q.equation u j.mem).1
  have k : Integrable (jump u) Q :=
    (w.integrable clockEnd).sub (w.integrable clockZero)
  have m₀ : MeasurableSet G := available.le _ _ g
  have e : (∫ z in G, -jump u z ∂Q) = 0 := by
    have e₀ : clockZero ≤ clockEnd := by change (0:ℝ) ≤ 10; norm_num
    unfold jump
    rw [integral_neg,integral_sub (w.integrable clockEnd).restrict
      (w.integrable clockZero).restrict, w.setIntegral_eq e₀ g,sub_self,neg_zero]
  refine le_trans ?_ e.le
  apply integral_mono_ae (debt_mean o q t m h a b c).1.restrict k.neg.restrict
  filter_upwards [ae_restrict_of_ae (j.path o q t m l p H),ae_restrict_of_ae v,
    ae_restrict_mem m₀] with z x y f
  exact x (y f)

/-- The two tests can have different drift fields and even different
risk sets. Each path is charged to its own sign chosen at entry. -/
theorem both {u' : Jet Kinetic.State} {U' : Set Space}
    (j : Account D y i u T V U a b c) (j' : Account D y i u' T V U' a b c)
    (o : Cuts.Regular D) (q : Process D y i Q)
    (t : MeasurableSet T) (m : MeasurableSet V) (l : MeasurableSet U) (l' : MeasurableSet U')
    (p : 0 ≤ c) (g : MeasurableSet[available clockZero] G) (h : MeasurableSet H)
    (v : ∀ᵐ z ∂Q, z ∈ G → seen U z → z ∈ H)
    (v' : ∀ᵐ z ∂Q, z ∉ G → seen U' z → z ∈ H) :
    a * (occupied D y i 0 10).real T ≤ b * coverage D y i Q V + 12 * c * Q.real H := by
  obtain ⟨x,e⟩ := debt_mean o q t m h a b c
  rw [← integral_add_compl (available.le _ _ g) x] at e
  have a₁ := j.pay o q t m l p g h v
  have a₂ := j'.pay o q t m l' p g.compl h v'
  linarith only [a₁,a₂,e]

end Touch
end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
