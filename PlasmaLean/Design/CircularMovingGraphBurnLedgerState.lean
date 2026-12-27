/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphGasFloorMoment

/-! # Charged pressure and bath powers in the two-state D–T burn model -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Set MeasureTheory

/-- All quantities normalized per initial electron at a single time. -/
structure State where
  b : ℝ
  fast : ℝ
  ash : ℝ
  WF : ℝ
  lost : ℝ
  R : ℝ
  Y : ℝ
  L : ℝ
  N : ℝ

namespace State
variable (s : State)

def e := 1-2*(s.b-s.fast-s.ash)
def fuel := 1/2-s.b
def ion := 2*s.fuel + 4*(s.fast+s.ash)
def WE := 22.5+s.lost-s.WF-22.5*s.ash
def u := s.WE/s.e
def J := 4*s.fast
def H := s.e/2
def Z := 22.5*s.ash+2*s.ash*s.u
def D := min (3400*s.J) (4*s.WF-22.5*s.J)
def G := 4*s.WF-22.5*s.J-s.D
def B := (5.35/160.2176634)*10*s.N*s.e*s.ion*Real.sqrt (2*s.u/3)
def C := s.Y-s.L+s.H-s.B-s.Z-s.G

/-- Bounds from the accepted channel and the two inventory equations. -/
structure Bounds : Prop where
  burn : s.b < 0.06775
  fast : 0 ≤ s.fast ∧ s.fast ≤ 0.006775/4
  ash : 0 ≤ s.ash ∧ s.ash ≤ 0.006775
  stock : s.fast+s.ash ≤ s.b
  alpha : 3500*s.fast ≤ s.WF ∧ s.WF ≤ 3900*s.fast
  lost : 0 ≤ s.lost ∧ s.lost ≤ 191/40
  rate : 0.0029 < s.R ∧ s.R < 0.006775
  power : 3500*s.R ≤ s.Y ∧ s.Y ≤ 3900*s.R
  charge : 0 ≤ s.L ∧ s.L ≤ 400*s.R
  density : 0.9 ≤ s.N ∧ s.N ≤ 1

theorem neutral : 2*s.fuel+2*(s.fast+s.ash) = s.e := by unfold e fuel; ring

theorem pressure : (2:ℝ)/3*((22.5-s.lost)+s.WF+22.5*s.ash+s.WE) = 30 := by
  unfold WE
  ring

variable {s}

theorem Bounds.numbers (h : s.Bounds) :
    0.432 < s.fuel ∧ 0.8645 < s.e ∧ s.e ≤ 1 ∧ 0.8645 < s.ion ∧ s.ion < 1.1355 := by
  unfold ion fuel e
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith [h.burn,h.fast.1,h.ash.1,h.stock]

theorem Bounds.temp (h : s.Bounds) :
    15.7 < s.u ∧ s.u < 32 ∧ 10.4 < 2*s.u/3 := by
  obtain ⟨_,l,r,_⟩ := h.numbers
  have p : 0 < s.e := by linarith
  have low : 15.7 < s.u := by
    rw [u,lt_div_iff₀ p]
    unfold WE
    linarith [h.lost.1,h.alpha.2,h.fast.2,h.ash.2]
  refine ⟨low,?_,by linarith⟩
  rw [u,div_lt_iff₀ p]
  unfold WE
  linarith [h.lost.2,h.alpha.1,h.fast.1,h.ash.1]

theorem Bounds.deposit (h : s.Bounds) : s.D = 3400*s.J := by
  unfold D J
  exact min_eq_left (by linarith [h.alpha.1,h.fast.1])

theorem Bounds.drain (h : s.Bounds) : 0 ≤ s.G ∧ s.G < 3.24 := by
  rw [G,h.deposit,J]
  constructor <;> linarith [h.alpha.1,h.alpha.2,h.fast.1,h.fast.2]

theorem Bounds.exhaust (h : s.Bounds) : 0 ≤ s.Z ∧ s.Z < 0.6 := by
  unfold Z
  constructor <;> nlinarith [h.ash.1,h.ash.2,h.temp.1,h.temp.2.1]

theorem Bounds.radiation (h : s.Bounds) : 0.7 < s.B ∧ s.B < 1.8 := by
  obtain ⟨_,el,er,il,ir⟩ := h.numbers
  have pe : 0 < s.e := by linarith
  have pi : 0 < s.ion := by linarith
  have pn : 0 < s.N := by linarith [h.density.1]
  have root : 3.2 ≤ Real.sqrt (2*s.u/3) ∧ Real.sqrt (2*s.u/3) ≤ 4.7 := by
    have p : 0 ≤ 2*s.u/3 := by linarith [h.temp.1]
    constructor <;> nlinarith [Real.sq_sqrt p, Real.sqrt_nonneg (2*s.u/3),h.temp.1,h.temp.2.1]
  unfold B
  constructor
  · apply lt_of_lt_of_le (b:=(5.35/160.2176634)*10*0.9*0.8645*0.8645*3.2) (by norm_num)
    gcongr
    · exact h.density.1
    · exact root.1
  · apply lt_of_le_of_lt (b:=(5.35/160.2176634)*10*1*1*1.1355*4.7) _ (by norm_num)
    gcongr
    · exact h.density.2
    · exact root.2

theorem Bounds.cooling (h : s.Bounds) : 3 < s.C ∧ s.C < 27 := by
  unfold C H
  constructor <;> linarith [h.rate.1,h.rate.2,h.power.1,h.power.2,h.charge.1,h.charge.2,
    h.numbers.2.1,h.numbers.2.2.1,h.radiation.1,h.radiation.2,h.drain.1,h.drain.2,
    h.exhaust.1,h.exhaust.2]

/-- Heating, cooling and pair extraction all have nonnegative rates. -/
theorem Bounds.positive (h : s.Bounds) :
    0 ≤ (s.D+s.H)/(s.e*(40-s.u)) ∧ 0 ≤ (s.B+s.C)/(s.e*(s.u-10)) ∧
    0 ≤ 2*s.ash/s.e := by
  have pe : 0 < s.e := by linarith [h.numbers.2.1]
  have l : 0 < s.u-10 := by linarith [h.temp.1]
  have r : 0 < 40-s.u := by linarith [h.temp.2.1]
  have ht : 0 ≤ s.D+s.H := by rw [h.deposit,J,H]; linarith [h.fast.1]
  have hc : 0 ≤ s.B+s.C := by linarith [h.radiation.1,h.cooling.1]
  have ha := h.ash.1
  exact ⟨div_nonneg ht (by positivity),div_nonneg hc (by positivity),by positivity⟩

end State

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
