/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltScaleLow

/-! # Discrete and continuous residuals with the launch cutoff -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

variable {m α ρ D r R M N ε : ℝ} {χ : ℝ → ℝ} {ℓ : Space → Space}
    {a : Space → Space → ℝ} {f : Response} {w : Ray} {p : Space} {ξ : ℝ}

open Rel.Collision
namespace Scale

variable {C S B L δ : ℝ}

theorem small_price (ha : 0 ≤ α) (pc : 0 ≤ C) (pe : 0 < ε)
    (cut : Cut χ ρ D) (small : (α/ρ^3 + (α/ρ^3)^2)*C*ε ≤ 1)
    (l : ρ ≤ ‖p‖) :
    χ ‖p‖ * ν α p * C * ε ≤ 1 ∧ χ ‖p‖ * (ν α p)^2 * C * ε ≤ 1 := by
  have i := nonnegative ha p
  have j := cut.pos
  have k : ν α p ≤ α/ρ^3 :=
    div_le_div_of_nonneg_left ha (by positivity) (pow_le_pow_left₀ j.le l _)
  have d {t : ℝ} (u : 0 ≤ t) (v : t ≤ α/ρ^3+(α/ρ^3)^2) :
      χ ‖p‖ * t * C * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left u (cut.range _).2).trans v) pc) pe.le).trans small
  exact ⟨d i (k.trans (le_add_of_nonneg_right (sq_nonneg _))),
    d (sq_nonneg _) ((pow_le_pow_left₀ i k _).trans (le_add_of_nonneg_left (by positivity)))⟩

theorem boundary_error {u v x y b : ℝ} (h : y ∈ Icc (0:ℝ) 1)
    (launch : |u-y*v| ≤ 1) (disc : |x-v| ≤ 1) (tail : |(y-1)*x| ≤ b) :
    |u-x| ≤ 2+b := by
  have j : |y*(v-x)| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg h.1,abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) h.2).trans disc
  rw [show u-x = (u-y*v)+y*(v-x)+(y-1)*x by ring]
  exact (abs_add_le _ _).trans (add_le_add
    (((abs_add_le _ _).trans (add_le_add launch j)).trans_eq (by norm_num)) tail)

theorem tail {x : ℝ} (cut : Cut χ ρ D) (h : |x| ≤ B/‖p‖^2) :
    |(χ ‖p‖-1)*x| ≤ (if ‖p‖ ≤ 2*ρ then B/‖p‖^2 else 0) := by
  split
  · rw [abs_mul]
    have j := cut.range ‖p‖
    have i : |χ ‖p‖-1| ≤ 1 := abs_le.mpr ⟨by linarith [j.1],by linarith [j.2]⟩
    exact (mul_le_of_le_one_left (abs_nonneg _) i).trans h
  next k => simp [cut.high _ (not_le.mp k).le]

end Scale

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
