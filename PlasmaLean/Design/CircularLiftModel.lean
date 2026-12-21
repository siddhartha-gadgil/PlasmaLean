/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLiftCorrections
public import PlasmaLean.Design.CircularLiftReality
public import PlasmaLean.Design.CircularNewtonSelection

/-! # Compatibility with the real Hamiltonian on the seed neighborhood -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric JetData
namespace Setup
variable {q : Plan} {u : Setup q} {g : Lift} {ω : ℝ} {n : ℕ}
  {w : Allowed q ω}

def Compatible (u : Setup q) (t : ℝ) {H V : Ham} {m M : ℝ} (U : Domain H V m M) :=
  ∀ (z : ℝ × ℝ) (v : State5), dist v ((u.seed t).state (embedPoint z)) ≤ q.r/2 →
    v.1.im = 0 → v.2.1.im = 0 → v.2.2.1.im = 0 → v.2.2.2.1.im = 0 → v.2.2.2.2.im = 0 →
    let P := v.2.2.2.2 / v.2.2.1
    ((v.1.re,z.2),P.re) ∈ U.S ∧
    (u.H t (embedPoint z) (v.1,P)).re = H (v.1.re,z.2) P.re ∧
    (u.V t (embedPoint z) (v.1,P)).re = V (v.1.re,z.2) P.re

theorem Stage.restrict {H V : Ham} {m M t : ℝ} {U : Domain H V m M}
    (h : u.Stage ω n g) (ht : (t:ℂ) ∈ ball (0:ℂ) q.ρ)
    (comp : u.Compatible t U) (z : ℝ × ℝ) :
    let X := slice (g t).X
    let W := slice (g t).W
    Newton.state X W z ∈ U.S ∧ |energyError H X W z| ≤ q.run.budget.e n ∧
    |flowError V ω X W z| ≤ q.run.budget.e n := by
  have ps : 0 < q.run.width n := by linarith [q.run.room n,q.run.pos n]
  have hz : embedPoint z ∈ strip (q.run.width n) := by simp [embedPoint,strip,ps]
  have sm := h.smooth.smooth t ht
  have re := h.smooth.real t ht (Complex.ofReal_im t)
  obtain ⟨a,b,c,d,e⟩ := Labels.derivatives_real ps sm re z
  obtain ⟨inside,hH,hV⟩ := comp z _ ((h.near t ht _ hz).trans (q.spent_le n)) a b c d e
  have mom := Labels.slice_state ps sm re z
  have err := h.error t ht _ hz
  simp only [defect,errorSize,max_le_iff] at err
  have energy := (Complex.abs_re_le_norm _).trans err.1
  have wind := (Complex.abs_re_le_norm _).trans err.2.1
  dsimp only
  refine ⟨?_,?_,?_⟩
  · change ((slice (g t).X z,z.2),(Newton.state _ _ z).2) ∈ _
    rw [mom]
    exact inside
  · unfold energyError
    simp only [Function.uncurry]
    rw [mom,slice_deriv ps sm.w,slice_deriv ps sm.x]
    simp only [JetData.energy,Complex.add_re,Complex.sub_re,Complex.mul_re,b,hH,mul_zero,
      sub_zero] at energy
    simpa [Labels.state,readState,embedPoint,Newton.state,slice,Function.uncurry] using energy
  · unfold flowError
    rw [slice_deriv ps sm.x,slice_deriv ps sm.x]
    simp only [JetData.winding,Complex.add_re,Complex.sub_re,Complex.mul_re,hV,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero] at wind
    simp only [Function.uncurry]
    rw [mom]
    simpa [Labels.state,readState,embedPoint,Newton.state,slice] using wind

end Setup

end PlasmaLean.Circular.CoilControl.Newton
