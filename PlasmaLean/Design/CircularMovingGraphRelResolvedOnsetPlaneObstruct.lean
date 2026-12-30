/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetPlaneFlux

/-! # Obstruction from a one-sided test against a solenoidal row -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

namespace Onset

open InnerProductSpace

variable {w : ℝ} {x z e : Space} {O : Set Space}

namespace Plane
open Asymptotics

variable {κ : Space → ℝ} {A : Space → Space} {H : ℝ → ℝ} {C η δ : ℝ}

variable {P Q j : Space → Space} {D a : ℝ} {h g : ℝ → ℝ}


theorem obstruct (cj : ContDiff ℝ 1 j) (kj : HasCompactSupport j) (dj : ∀ z, fieldDiv j z = 0)
    (s : ∀ x, 0 ≤ level e D x → ContDiffAt ℝ 1 A x) (ka : HasCompactSupport A)
    (p : ∀ x, 0 ≤ level e D x → 0 ≤ ⟪A x,e⟫)
    (q : ∀ᵐ x ∂volume, 0 ≤ level e D x → 0 ≤ fieldDiv A x + ⟪e,j x⟫)
    (k : Continuous κ) (m : ∃ x, 0 < level e D x ∧ 0 < κ x)
    (g : ∀ x, 0 < level e D x → 0 < κ x → 0 < ⟪A x,e⟫) : False := by
  let Y := test e D A j
  have c : ContDiff ℝ 1 Y := test_smooth cj s
  have b : HasCompactSupport Y :=
    (ka.smul_left (f:=bump ∘ level e D)).add (kj.smul_left (f:=integ bump ∘ level e D))
  have u : 0 ≤ᵐ[volume] fieldDiv Y := by
    filter_upwards [q] with y hy
    change 0 ≤ fieldDiv (test e D A j) y
    rw [test_div cj dj s]
    rcases le_total 0 (level e D y) with l|l
    · exact add_nonneg (mul_nonneg (le_max_right _ _) (p y l))
        (mul_nonneg (bump_nonneg l) (hy l))
    rw [max_eq_right l,bump_zero l]
    simp
  have r := integrable_fieldDiv c (show IsCompact (tsupport Y) from b)
    (fun _ l => image_eq_zero_of_notMem_tsupport l)
  have t := (integral_eq_zero_iff_of_nonneg_ae u r).mp (integral_fieldDiv_eq_zero c b)
  let U := {x | 0 < level e D x} ∩ {x | 0 < κ x}
  have o : IsOpen U := (isOpen_lt continuous_const (level_smooth e D).continuous).inter
    (isOpen_lt continuous_const k)
  have l : ∀ᵐ x ∂volume, x ∉ U := by
    filter_upwards [q,t] with x hx tx
    rintro ⟨v,a⟩
    change 0 < level e D x at v
    change fieldDiv (test e D A j) x = 0 at tx
    rw [test_div cj dj s] at tx
    exact (add_pos_of_pos_of_nonneg
      (mul_pos (lt_max_of_lt_left v) (g _ v a)) (mul_nonneg (bump_nonneg v.le)
        (hx v.le))).ne tx.symm
  exact (o.measure_pos volume m).ne' (by simpa [ae_iff] using l)

end Plane

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
