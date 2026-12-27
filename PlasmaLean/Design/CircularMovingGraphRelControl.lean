/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelStocks
public import PlasmaLean.Design.CircularMovingGraphRelProfileCalibrate

/-! # The homogeneous relativistic controller and cooling switch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
open MeasureTheory Set PlasmaLean.Circular.Construction.Flow.Persist.Burn


/-- Controller parameters and the trajectories to which they are applied.
N is the local number of initial electrons in units of the core density. -/
structure Control where
  r : Rates
  s : Stocks r
  p : Calibrated
  U : ℝ
  N : ℝ
  fuel : U ∈ Ioc 22.49 22.5
  density : N ∈ Icc 0.9 1

namespace Control

variable (c : Control) {t : ℝ}

def readout (h : t ∈ Icc 0 10) := c.s.state c.fuel c.p.helium.2.2 h

def ash (t : ℝ) := c.s.burn t - c.s.fast t
def u (t : ℝ) := 48 - c.U + c.s.lost t - c.s.weight t - c.p.ash.pressure*c.ash t
def k (t : ℝ) := mix (c.u t) c.p.low.energy c.p.high.energy
def slope := (c.p.high.energy-c.p.low.energy)/18
def transfer (t : ℝ) := 3*c.s.fast t
def heat (t : ℝ) := 3*c.s.energy t - 22.5*c.transfer t
def G (t : ℝ) := c.r.loss t-c.r.pressure t+3*c.s.weight t-c.p.ash.pressure*c.transfer t
def power (t : ℝ) := c.heat t-c.slope*c.G t
def B (t : ℝ) := (5.35/160.2176634)*10*c.N*(1+2*c.s.burn t)*Real.sqrt (2*c.k t/3)
def C (t : ℝ) := (c.power t-c.B t)*Real.smoothTransition (c.N*(c.power t-c.B t))

theorem dash (h : t ∈ Icc 0 10) : HasDerivAt c.ash (c.transfer t) t := by
  unfold ash transfer
  convert (c.s.db t h).sub (c.s.df t h) using 1
  ring

theorem du (h : t ∈ Icc 0 10) : HasDerivAt c.u (c.G t) t := by
  unfold u G
  convert (((c.s.dl t h).const_add (48-c.U)).sub (c.s.dw t h)).sub
    ((c.dash h).const_mul c.p.ash.pressure) using 1
  ring

theorem dk (h : t ∈ Icc 0 10) : HasDerivAt c.k (c.slope*c.G t) t := by
  have e : c.k = fun t => c.p.low.energy+c.slope*(c.u t-13) := by
    funext v
    unfold k slope mix
    ring
  rw [e]
  exact (((c.du h).sub_const 13).const_mul c.slope).const_add _

theorem launch : c.u 0 = 48-c.U := by
  simp [u,ash,c.s.zl,c.s.zw,c.s.zb,c.s.zf]

theorem charge (t : ℝ) : 2*(1/2-c.s.burn t)+2*(c.s.fast t+c.ash t) = 1 := by
  unfold ash
  ring

theorem plateau (h : t ∈ Icc 0 10) :
    3.74 < c.k t-c.p.low.energy ∧ 0.9 < c.p.high.energy-c.k t :=
  (c.readout h).denominators c.p.electrons.1 c.p.electrons.2.1

theorem heating (h : t ∈ Icc 0 10) : 0 ≤ c.heat t := by
  unfold heat transfer
  linarith only [(c.s.transferred h).2.2.2]

theorem radiation (h : t ∈ Icc 0 10) : c.B t ∈ Ico 0 1.8 := by
  have b : c.s.burn t ∈ Ico 0 0.0652 := (c.readout h).events
  have p := b.1
  have n : 0 ≤ c.N := le_trans (by norm_num) c.density.1
  have e : c.k t ∈ Ioo 16.74 31.65 :=
    (c.readout h).kinetic c.p.electrons.1 c.p.electrons.2.1
  have r : Real.sqrt (2*c.k t/3) ≤ 4.7 := by
    nlinarith only [Real.sq_sqrt (by linarith only [e.1] : 0 ≤ 2*c.k t/3),e.2]
  unfold B
  refine ⟨by positivity,lt_of_le_of_lt
    (b := (5.35/160.2176634)*10*1*1.1304*4.7) ?_ (by norm_num)⟩
  have y : 1+2*c.s.burn t ≤ 1.1304 := by linarith only [b.2]
  gcongr
  exact c.density.2

/-- The global switch argument is strictly inside the full cooling region.
The power and deposition rates in the second identity are per initial electron. -/
theorem switch (h : t ∈ Icc 0 10) :
    6.85 < c.N*(c.power t-c.B t) ∧ c.B t+c.C t = c.power t := by
  obtain ⟨_,a,b,_,d,_⟩ := c.r.bounds t h
  obtain ⟨_,i,j,_⟩ := c.s.transferred h
  have l : 6.85 < c.N*(c.power t-c.B t) :=
    cooling_margin c.density.1 (c.r.intensity t h).1.le a d
      (mul_le_mul_of_nonneg_left i (by norm_num : (0:ℝ) ≤ 3)) (by linarith only [j])
      c.p.helium.2.2.1 (c.s.counts h).1 (c.radiation h).2 c.p.slope
  refine ⟨l,?_⟩
  rw [C,Real.smoothTransition.one_of_one_le (by linarith only [l] :
    1 ≤ c.N*(c.power t-c.B t))]
  ring

theorem cooling (h : t ∈ Icc 0 10) : 6.85 < c.C t := by
  have a := c.switch h
  have b : 6.85 < c.N*c.C t := by
    simpa only [← a.2,add_sub_cancel_left] using a.1
  have m : 0 < c.N := by linarith only [c.density.1]
  have k : 0 < c.C t := pos_of_mul_pos_right (by linarith only [b] : 0 < c.N*c.C t) m.le
  exact b.trans_le (mul_le_of_le_one_left k.le c.density.2)

theorem electron_balance (h : t ∈ Icc 0 10) :
    HasDerivAt c.k (c.heat t-c.B t-c.C t) t := by
  have s := (c.switch h).2
  unfold power at s
  convert c.dk h using 1
  linarith only [s]

theorem continuous_heat : ContinuousOn c.heat (Icc 0 10) := by
  have e : ContinuousOn c.s.energy (Icc 0 10) :=
    fun v h => (c.s.de v h).continuousAt.continuousWithinAt
  have f : ContinuousOn c.s.fast (Icc 0 10) :=
    fun v h => (c.s.df v h).continuousAt.continuousWithinAt
  unfold heat transfer
  fun_prop

theorem continuous_B : ContinuousOn c.B (Icc 0 10) := by
  have b : ContinuousOn c.s.burn (Icc 0 10) :=
    fun v h => (c.s.db v h).continuousAt.continuousWithinAt
  have e : ContinuousOn c.k (Icc 0 10) :=
    fun _ h => (c.dk h).continuousAt.continuousWithinAt
  unfold B
  fun_prop

theorem continuous_C : ContinuousOn c.C (Icc 0 10) := by
  have w : ContinuousOn c.s.weight (Icc 0 10) :=
    fun v h => (c.s.dw v h).continuousAt.continuousWithinAt
  have f : ContinuousOn c.s.fast (Icc 0 10) :=
    fun v h => (c.s.df v h).continuousAt.continuousWithinAt
  have g : ContinuousOn c.G (Icc 0 10) :=
    ((c.r.cL.sub c.r.cU).add (continuousOn_const.mul w)).sub
      (continuousOn_const.mul (continuousOn_const.mul f))
  have q : ContinuousOn c.power (Icc 0 10) :=
    c.continuous_heat.sub (continuousOn_const.mul g)
  apply (q.sub c.continuous_B).congr
  intro v h
  rw [Pi.sub_apply]
  linarith only [(c.switch h).2]

end Control

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
