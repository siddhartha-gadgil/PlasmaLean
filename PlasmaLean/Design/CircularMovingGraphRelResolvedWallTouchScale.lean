/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTouchReady

/-! # Balance the detector width against the normal occupation -/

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

variable {a b t s : ℝ}

def tax (B C s : ℝ) := 12 * (price B C * s + C * B / s)

theorem income_eq (R n a : ℝ) (p : 0 < s) (v : 0 < η) :
    bonus R n (η ^ 2) (s * η) * (a * (s * η)) = R * n * a * η ^ 2 := by
  unfold bonus
  field_simp

theorem bill_eq (B C b m : ℝ) (p : 0 < s) (v : 0 < η) :
    debit B C (s * η) * (b * (s * η)) + 12 * extra B C (s * η) (η ^ 2) * m =
      price B C * b * s ^ 2 * η ^ 2 + tax B C s * η * m := by
  unfold extra debit tax
  field_simp

def Scaled (B C R n a b s t : ℝ) : Prop :=
  ∀ η > (0 : ℝ), ∀ O S m : ℝ, a * (s * η) ≤ O → S ≤ b * (s * η) →
    bonus R n (η ^ 2) (s * η) * O ≤ debit B C (s * η) * S +
      12 * extra B C (s * η) (η ^ 2) * m → t * η ≤ m

theorem scaled (co : Curvature C R) (v : 1 ≤ B) (g : 0 < n) (k : 0 < a) (h : 0 < b) :
    ∃ s > (0 : ℝ), ∃ t > (0 : ℝ), Scaled B C R n a b s t := by
  have rp := co.positive
  have cp := zero_lt_one.trans_le co.cap
  have bp := zero_lt_one.trans_le v
  have pp : 0 < price B C := by unfold price; positivity
  let s := min 1 (R * n * a / 2 / (price B C * b))
  have sp : 0 < s := by unfold s; positivity
  have sh : price B C * b * s ^ 2 ≤ R * n * a / 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one sp.le (min_le_left ..) (by norm_num : 2 ≠ 0))
      (mul_pos pp h).le).trans ((le_div_iff₀' (mul_pos pp h)).mp (min_le_right ..))
  have tp : 0 < tax B C s := by unfold tax; positivity
  refine ⟨s,sp,R * n * a / 2 / tax B C s,by positivity,?_⟩
  intro η e O S m u w l
  have j : R * n * a * η ^ 2 ≤ price B C * b * s ^ 2 * η ^ 2 + tax B C s * η * m := by
    rw [← income_eq R n a sp e,← bill_eq B C b m sp e]
    exact (mul_le_mul_of_nonneg_left u (by unfold bonus; positivity)).trans
      (l.trans (add_le_add_left (mul_le_mul_of_nonneg_left w (by unfold debit; positivity)) _))
  rw [div_mul_eq_mul_div, div_le_iff₀ tp]
  apply (mul_le_mul_iff_left₀ e).mp
  linarith only [j,mul_le_mul_of_nonneg_right sh (sq_nonneg η)]

end Touch
end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
