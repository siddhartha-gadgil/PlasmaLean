/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTransportAlgebra
public import PlasmaLean.Design.CircularTransportMean
public import PlasmaLean.Design.CircularNewtonVariation

/-! # The two triangular angular corrections -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

/-- E is the energy residual, T is R/J, and Q is Hpp/J². -/
structure Sources where
  E : Angular
  T : Angular
  Q : Angular

structure Scale where
  ω : ℝ
  γ : ℝ
  s : ℝ
  σ : ℝ
  e : ℝ
  M : ℝ
  m : ℝ
  hp : 0 < γ
  hg : γ ≤ 1
  hw : ω ∈ retained γ 3
  hs : 0 < σ
  hu : σ ≤ 1
  room : 2*σ < s
  he : 0 ≤ e
  hM : 0 ≤ M
  hm : 0 < m

namespace Scale
variable (p : Scale)

def value (a : ℝ) := 55296*(a/p.γ)/p.σ^5
def slope (a : ℝ) := 884736*(a/p.γ)/p.σ^6
def first := p.e + p.e
def raw := p.e + p.M * p.slope p.first
def beta := p.raw / p.m
def second := p.raw + p.beta * p.M

theorem inner : p.σ < p.s-p.σ := by linarith [p.room]
theorem mid : p.σ < p.s := by linarith [p.room,p.hs]
theorem pos : 0 < p.s := p.hs.trans p.mid
theorem first_nn : 0 ≤ p.first := add_nonneg p.he p.he
theorem slope_nn {a : ℝ} (ha : 0 ≤ a) : 0 ≤ p.slope a := by
  have := p.hs
  have := p.hp
  unfold slope
  positivity
theorem raw_nn : 0 ≤ p.raw := add_nonneg p.he (mul_nonneg p.hM (p.slope_nn p.first_nn))
theorem beta_nn : 0 ≤ p.beta := div_nonneg p.raw_nn p.hm.le
theorem second_nn : 0 ≤ p.second := add_nonneg p.raw_nn (mul_nonneg p.beta_nn p.hM)

end Scale

namespace Sources
variable (b : Sources) (ω : ℝ)

def first : Angular := fun z => -b.E z + mean b.E
def v := primitive ω b.first
def va : Angular := fun z => fderiv ℂ (b.v ω) z (1,0)
def raw : Angular := fun z => b.T z + b.Q z * b.va ω z
def beta := -mean (b.raw ω) / mean b.Q
def kappa := -mean b.E - (ω:ℂ)*b.beta ω
def second : Angular := fun z => b.raw ω z + b.beta ω*b.Q z
def xi := primitive ω (b.second ω)
def step (z : Angles) : Step :=
  ⟨b.xi ω z, fderiv ℂ (b.xi ω) z (1,0), fderiv ℂ (b.xi ω) z (0,1),
   b.va ω z, fderiv ℂ (b.v ω) z (0,1), b.beta ω,b.kappa ω⟩

structure Valid (p : Scale) : Prop where
  E : StripFunction p.s p.e b.E
  T : StripFunction p.s p.e b.T
  Q : StripFunction p.s p.M b.Q
  twist : p.m ≤ ‖mean b.Q‖

end Sources

end PlasmaLean.Circular.CoilControl.Newton
