/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTransportSources

/-! # Solving the energy equation and removing its mean -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace Sources.Valid
variable {p : Scale} {b : Sources} (h : b.Valid p)
include h

theorem first : StripFunction p.s p.first b.first :=
  h.E.negative.plus (StripFunction.scalar (mean_bound p.pos h.E))

theorem first_zero : mean b.first = 0 := by
  have neg : mean (fun z => -b.E z) = -mean b.E := by
    simpa using mean_mul (-1) b.E
  unfold Sources.first
  rw [mean_add (h.E.negative.trace p.pos) continuous_const,neg,mean_const,neg_add_cancel]

theorem energy :
    StripFunction (p.s-p.σ) (p.value p.first) (b.v p.ω) ∧ mean (b.v p.ω) = 0 ∧
      (RealTrace b.first → RealTrace (b.v p.ω)) ∧
      ∀ z ∈ strip (p.s-p.σ), fderiv ℂ (b.v p.ω) z ((p.ω:ℂ),1) = b.first z ∧
        ‖fderiv ℂ (b.v p.ω) z‖ ≤ p.slope p.first :=
  cohomology p.hp p.hg p.hw p.first_nn h.first h.first_zero p.hs p.hu p.mid

theorem ne : mean b.Q ≠ 0 := norm_pos_iff.mp (p.hm.trans_le h.twist)

end Sources.Valid

end PlasmaLean.Circular.CoilControl.Newton
