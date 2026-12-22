/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpEndpointScale

/-! # Strict bounds for both sheet currents and their sum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

theorem current_bounds {L l μ β j τ : ℝ} (pl : 0 < l) (ll : l ≤ L) (pm : 0 < μ)
    (cur : |L*(2*π*β)/μ| ∈ Ioo 0 τ) (opp : β*(j-β) < 0) (same : 0 < β*j) :
    let i := l*(2*π*β)/μ
    let e := l*(2*π*j)/μ
    i*(e-i) < 0 ∧ |i| < τ ∧ |e-i| ∈ Ioo 0 |i| ∧ |e| ∈ Ioo 0 |i| := by
  let i := l*(2*π*β)/μ
  let e := l*(2*π*j)/μ
  have cap : |i| < τ := by
    apply lt_of_le_of_lt _ cur.2
    unfold i
    rw [abs_div,abs_div,abs_mul,abs_mul L,abs_of_pos pl,abs_of_pos (pl.trans_le ll)]
    gcongr
  have a : i*(e-i) < 0 := by
    convert mul_neg_of_pos_of_neg (by positivity : 0 < (l*2*π/μ)^2) opp using 1
    unfold i e
    ring
  have b : 0 < i*e := by
    convert mul_pos (by positivity : 0 < (l*2*π/μ)^2) same using 1
    unfold i e
    ring
  refine ⟨a,cap,?_⟩
  change |e-i| ∈ Ioo 0 |i| ∧ |e| ∈ Ioo 0 |i|
  rcases mul_pos_iff.mp b with ⟨p,q⟩|⟨p,q⟩
  · have h := neg_of_mul_neg_right a p.le
    rw [abs_of_neg h,abs_of_pos p,abs_of_pos q]
    exact ⟨⟨by linarith,by linarith⟩,q,by linarith⟩
  · have h := pos_of_mul_neg_right a p.le
    rw [abs_of_pos h,abs_of_neg p,abs_of_neg q]
    exact ⟨⟨h,by linarith⟩,by linarith,by linarith⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
