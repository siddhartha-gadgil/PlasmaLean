/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallDiffusionContact

/-! # A fixed-distance contact bound from number and force alone -/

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
variable {d K β : ℝ} {A U S : Set Space} {Q E : Measure Book}

/-- The coefficient of the inverse scattering rate. Here N counts
entries and F is the integrated norm of the Lorentz acceleration. -/
def coefficient (P d N F : ℝ) :=
  SI.light / 2 * ((2 * endpoint P d + 10 * streaming P d) * N + forcing P d * F)

variable {N F : ℝ}

theorem coefficient_nonneg (hp : 0 < P) (hd : 0 < d) (hn : 0 ≤ N) (hf : 0 ≤ F) :
    0 ≤ coefficient P d N F := by
  have := endpoint_nonneg hp hd
  have := streaming_nonneg hp d
  have := forcing_nonneg P hd
  have := light_pos
  unfold coefficient
  positivity

def Budget (D : Set Space) (y : SI.System W) (i : Fin 4) (N F : ℝ) :=
  (incoming D y i 0 10).real univ ≤ N ∧
    (∫ z, ‖lorentz y i z‖ ∂occupied D y i 0 10) ≤ F

theorem Budget.nonneg (c : Budget D y i N F) : 0 ≤ N ∧ 0 ≤ F :=
  ⟨measureReal_nonneg.trans c.1, (integral_nonneg fun _ => norm_nonneg _).trans c.2⟩

theorem charge_le (b : Cuts.Regular D) (q : Process D y i Q)
    (hp : 0 < P) (hd : 0 < d) (ha : 0 < α) (c : Budget D y i N F) (S : Set Space) :
    charge D y i S P d α ≤ coefficient P d N F / α := by
  have t := (WallBudget.residence b q).trans (mul_le_mul_of_nonneg_left c.1 (by norm_num))
  have f := local_le b hp hd t c.2 S
  have g := gain_pos ha
  have := endpoint_nonneg hp hd
  unfold charge
  refine (add_le_add (mul_le_mul_of_nonneg_left c.1 (by positivity))
    (mul_le_mul_of_nonneg_left f g.le)).trans_eq ?_
  unfold coefficient gain
  ring

theorem uniform {Nₑ Fₑ : ℝ} (b : Cuts.Regular D)
    (q : Process D y i Q) (e : Process D y 2 E)
    (k : IsCompact A) (hd : 0 < d) (sep : ∀ x ∈ U, ∀ v ∈ A, d ≤ dist x v)
    (birth : Inheritance y K) (bal : Balance y) (hk : 0 ≤ K)
    (ini : (∫ z, outerCut A d z.2.1 ∂Kinetic.sample D y i 0) = 0)
    (ele : (∫ z, innerCut A d z.2.1 ∂Kinetic.sample D y 2 0) = 0)
    (hp : 0 < P) (si : Support D y i P) (se : Support D y 2 P)
    (ha : 0 < α) (hi : Rate y i α) (hb : 0 < β) (he : Rate y 2 β)
    (c : Budget D y i N F) (ce : Budget D y 2 Nₑ Fₑ) :
    arrivals Q U ≤ coefficient P d N F / α +
      K * 10 * (coefficient P d Nₑ Fₑ / β) :=
  (contact b q e k hd sep birth bal hk ini ele hp si se ha hi hb he).trans
    (add_le_add (charge_le b q hp hd ha c _)
      (mul_le_mul_of_nonneg_left (charge_le b e hp hd hb ce _) (by positivity)))

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
