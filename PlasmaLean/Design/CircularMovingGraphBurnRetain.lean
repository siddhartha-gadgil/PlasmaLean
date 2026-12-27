/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnCorrelationNominal

/-! # Retained helium and autonomous cooling with zero auxiliary input -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Retain
open MeasureTheory Set Fields
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Bosch


/-- Only the unchanged event observables, accumulated fuel loss and fast
reservoirs are inherited from the old two-state trajectory. -/
structure Stock where
  b : ℝ
  fast : ℝ
  WF : ℝ
  lost : ℝ
  R : ℝ
  Y : ℝ
  L : ℝ
  N : ℝ

def project (x : State) : Stock := ⟨x.b,x.fast,x.WF,x.lost,x.R,x.Y,x.L,x.N⟩

namespace Stock
variable (s : Stock)

def ash := s.b - s.fast
def fuel := 1/2 - s.b
def J := 4*s.fast
def D := 4*s.WF-22.5*s.J
def u := 22.5+s.lost-s.WF-22.5*s.ash
def thermal := 22.5-s.lost+22.5*s.ash+s.u
def B := (5.35/160.2176634)*10*s.N*(1+2*s.b)*Real.sqrt (2*s.u/3)
def P := s.Y-s.L
def C := (s.P-s.B)*Real.smoothTransition (s.N*(s.P-s.B))

structure Bounds : Prop where
  burn : s.b < 0.06775
  fast : s.fast ∈ Icc 0 (0.006775/4)
  ash : 0 ≤ s.ash
  alpha : 3500*s.fast ≤ s.WF ∧ s.WF < 6.05
  lost : 8*s.b ≤ s.lost ∧ s.lost ≤ 191/40
  rate : s.R ∈ Ioo 0.0029 0.006775
  power : 3540*s.R ≤ s.Y ∧ s.Y ≤ 3569.1*0.006775
  cost : s.L ∈ Icc 0 (400*s.R)
  density : s.N ∈ Icc 0.9 1

theorem charge : 2*s.fuel + 2*(s.fast+s.ash) = 1 := by unfold fuel ash; ring
theorem count : 1+2*s.fuel+s.fast+s.ash = 2-s.b := by unfold fuel ash; ring
theorem energy : s.thermal+s.WF = 45 := by unfold thermal u; ring

variable {s}
theorem Bounds.temp (h : s.Bounds) : 15.46 < s.u ∧ s.u ≤ 27.275 := by
  unfold u
  have a : s.ash ≤ s.b := sub_le_self _ h.fast.1
  constructor <;> linarith [h.alpha.1,h.alpha.2,h.fast.1,h.ash,h.lost.1,h.lost.2,h.burn]

theorem Bounds.heating (h : s.Bounds) : 0 ≤ s.D := by
  unfold D J
  linarith [h.alpha.1,h.fast.1]

theorem Bounds.radiation (h : s.Bounds) : 0 ≤ s.B ∧ s.B < 1.62 := by
  have p : 0 ≤ s.b := by have a := h.ash; unfold Stock.ash at a; linarith [h.fast.1]
  have n : 0 ≤ s.N := by linarith [h.density.1]
  have r : Real.sqrt (2*s.u/3) ≤ 4.265 := by
    nlinarith [Real.sq_sqrt (by linarith [h.temp.1] : 0 ≤ 2*s.u/3),h.temp.2]
  unfold B
  refine ⟨by positivity,?_⟩
  apply lt_of_le_of_lt (b:=(5.35/160.2176634)*10*1*1.1355*4.265) _ (by norm_num)
  have y : 1+2*s.b ≤ 1.1355 := by linarith [h.burn]
  gcongr
  exact h.density.2

theorem Bounds.switch (h : s.Bounds) : 1 < s.N*(s.P-s.B) ∧ s.B+s.C = s.P := by
  have e : 7.4 < s.P-s.B := by
    unfold P
    linarith [h.power.1,h.cost.2,h.rate.1,h.radiation.2]
  have p : 1 < s.N*(s.P-s.B) := by
    linarith only [mul_le_mul h.density.1 e.le (by norm_num) (by linarith [h.density.1])]
  refine ⟨p,?_⟩
  rw [C,Real.smoothTransition.one_of_one_le p.le]
  ring

theorem Bounds.cooling (h : s.Bounds) : 7.4 < s.C ∧ s.C < 24.2 := by
  have e := h.switch.2
  unfold P at e
  constructor <;> linarith [h.power.1,h.power.2,h.cost.1,h.cost.2,h.rate.1,
    h.radiation.1,h.radiation.2]

theorem Bounds.storage (h : s.Bounds) : 38.95 < s.thermal := by
  linarith [s.energy,h.alpha.2]

end Stock

abbrev I := Icc (0:ℝ) 10

structure Dynamics (x : ℝ → Stock) (t : ℝ) : Prop where
  burn : HasDerivAt (fun r => (x r).b) (x t).R t
  fuel : HasDerivAt (fun r => (x r).lost) (x t).L t
  fast : HasDerivAt (fun r => (x r).fast) ((x t).R-(x t).J) t
  stock : HasDerivAt (fun r => (x r).WF) ((x t).Y-4*(x t).WF) t
  ash : HasDerivAt (fun r => (x r).ash) (x t).J t
  electrons : HasDerivAt (fun r => (x r).u) ((x t).D-(x t).B-(x t).C) t
  thermal : HasDerivAt (fun r => (x r).thermal) (4*(x t).WF-(x t).B-(x t).C-(x t).L) t

theorem dynamics {x : ℝ → State} {t : ℝ} (r : Rates x t) (h : (project (x t)).Bounds) :
    Dynamics (project ∘ x) t := by
  have a : HasDerivAt (fun s => (project (x s)).ash) (project (x t)).J t := by
    convert r.burn.sub r.fast using 1
    · rfl
    change (x t).J = _
    ring
  have u : HasDerivAt (fun s => (project (x s)).u)
      ((project (x t)).D-(project (x t)).B-(project (x t)).C) t := by
    convert (((r.fuel.const_add 22.5).sub r.stock).sub (a.const_mul 22.5)) using 1
    · rfl
    unfold Stock.D
    have e := h.switch.2
    unfold Stock.P at e
    simp only [project] at e ⊢
    linarith
  refine ⟨r.burn,r.fuel,r.fast,r.stock,a,u,?_⟩
  convert (((r.fuel.const_sub 22.5).add (a.const_mul 22.5)).add u) using 1
  · rfl
  simp only [Function.comp_apply, Stock.D,project]
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Retain
