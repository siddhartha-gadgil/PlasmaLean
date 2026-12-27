/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnLedgerState

/-! # Relaxation, reservoir, and energy identities for a reference trajectory -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Set MeasureTheory

namespace State
variable {s : State}

/-- Moment of the three terms in the electron relaxation equation. -/
def source (s : State) (x hot cold : ℝ) :=
  (s.D+s.H)/(s.e*(40-s.u))*(s.e*hot-x) +
  (s.B+s.C)/(s.e*(s.u-10))*(s.e*cold-x) - 2*s.ash/s.e*x

theorem Bounds.electron (h : s.Bounds) :
    s.source s.e 1 1 = -2*s.ash ∧
    s.source s.WE 40 10 = s.D+s.H-s.B-s.C-2*s.ash*s.u := by
  have pe : s.e ≠ 0 := by linarith [h.numbers.2.1]
  have l : s.u-10 ≠ 0 := by linarith [h.temp.1]
  have r : 40-s.u ≠ 0 := by linarith [h.temp.2.1]
  have e : s.WE = s.e*s.u := by rw [u,mul_div_cancel₀ _ pe]
  unfold source
  rw [e]
  constructor
  · simp only [mul_one,sub_self,mul_zero]
    field_simp
    ring
  · rw [show s.e*40-s.e*s.u = s.e*(40-s.u) by ring,
      show s.e*10-s.e*s.u = -(s.e*(s.u-10)) by ring,
      div_mul_cancel₀ _ (mul_ne_zero pe r),mul_neg,div_mul_cancel₀ _ (mul_ne_zero pe l),
      ← mul_assoc (2*s.ash/s.e),div_mul_cancel₀ _ pe]
    ring

def thermal (s : State) := 22.5-s.lost+22.5*s.ash+s.WE
def neutron (s : State) := 17589*s.R+s.L-s.Y

end State

/-- Local balances of the fuel and two helium populations. -/
structure Rates (x : ℝ → State) (t : ℝ) : Prop where
  burn : HasDerivAt (fun r => (x r).b) (x t).R t
  fuel : HasDerivAt (fun r => (x r).lost) (x t).L t
  fast : HasDerivAt (fun r => (x r).fast) ((x t).R-(x t).J) t
  stock : HasDerivAt (fun r => (x r).WF) ((x t).Y-4*(x t).WF) t
  ash : HasDerivAt (fun r => (x r).ash) ((x t).J-(x t).ash) t

namespace Rates

variable {x : ℝ → State} {t : ℝ}
theorem exhaust (h : Rates x t) (p : (x t).Bounds) :
    HasDerivAt (fun r => (x r).e) ((x t).source (x t).e 1 1) t ∧
    HasDerivAt (fun r => (x r).WE) ((x t).source (x t).WE 40 10) t := by
  rw [p.electron.1,p.electron.2]
  constructor
  · convert (((h.burn.sub h.fast).sub h.ash).const_mul 2).const_sub 1 using 1
    · funext r
      simp only [State.e,Pi.sub_apply]
    · ring
  · convert (((h.fuel.const_add 22.5).sub h.stock).sub (h.ash.const_mul 22.5)) using 1
    · funext r
      simp only [State.WE,Pi.sub_apply]
    unfold State.C State.Z State.G
    ring

theorem reservoir (h : Rates x t) :
    HasDerivAt (fun r => (x r).WF)
      ((x t).Y-((x t).D+22.5*(x t).J)-(x t).G) t := by
  unfold State.G
  convert h.stock using 1
  ring

theorem ledger (h : Rates x t) :
    HasDerivAt (fun r => (x r).thermal)
      ((x t).H+((x t).D+22.5*(x t).J)-(x t).B-((x t).L+(x t).C+(x t).Z)) t ∧
    HasDerivAt (fun r => (x r).thermal+(x r).WF)
      (17589*(x t).R+(x t).H-(x t).neutron-(x t).B-(x t).C-(x t).Z-(x t).G) t := by
  have eq (r : ℝ) : (x r).thermal = 45-(x r).WF := by
    unfold State.thermal State.WE
    ring
  simp_rw [eq]
  constructor
  · convert h.stock.const_sub 45 using 1
    unfold State.C State.G
    ring
  · convert (h.stock.const_sub 45).add h.stock using 1
    unfold State.C State.neutron
    ring

end Rates

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
