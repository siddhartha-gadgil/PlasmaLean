/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Errors

/-! # The Fourier table applies at a general Jacobian -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

/-- The small-divisor condition uses the exact exponent and all positive
integer denominators. The Fourier table controls R/J as well as E and R,
so its error input is K times the printed error bound. -/
structure Test where
  η : ℝ
  ρ : ℝ
  K : ℝ
  ω : ℝ
  s : ℝ
  δ : ℝ
  e : ℝ
  diophantine : η ∈ Ioc (0:ℝ) (1/2)
  positive : 0 < ρ
  one : 1 ≤ K
  bounded : |ω| ≤ K
  good : ω ∈ retained η 3
  width : s ≤ 1
  pos : 0 < δ
  small : δ < s/4
  nonneg : 0 ≤ e

namespace Test
variable (a : Test)

theorem kp : 0 < a.K := by linarith [a.one]
theorem d1 : a.δ ≤ 1 := by linarith [a.small,a.width]
theorem room : 0 < a.s - 4*a.δ := by linarith [a.small]

def scale : Scale where
  ω := a.ω
  γ := a.η
  s := a.s
  σ := a.δ
  e := a.K*a.e
  M := twistCost a.ρ a.K
  m := 1/a.K
  hp := a.diophantine.1
  hg := by linarith [a.diophantine.2]
  hw := a.good
  hs := a.pos
  hu := a.d1
  room := by linarith [a.small,a.pos]
  he := mul_nonneg a.kp.le a.nonneg
  hM := (twistCost_pos a.positive a.one).le
  hm := one_div_pos.mpr a.kp

variable {H : Hamiltonian} {g : Labels}

theorem valid (c : Controlled H g a.s a.ρ a.K) (b : Errors H a.ω g a.s a.e) :
    (terms H g a.ω).Valid a.scale :=
  ⟨increase (c.energy_strip a.positive a.one b) (le_mul_of_one_le_left a.nonneg a.one),
   c.divided_strip a.positive a.one b, c.twist_strip a.positive a.one,
   c.twist.trans (Complex.re_le_norm _)⟩

theorem regular (c : Controlled H g a.s a.ρ a.K) (b : Errors H a.ω g a.s a.e) :
    Regular a.scale (terms H g a.ω) (jets H g a.ω) (a.K*a.K) := by
  have err (y) (hy : y ∈ strip a.s) := by
    have dh := (c.disc _ hy).diff (mem_ball_self a.positive)
    have dv := (c.disc _ hy).part_diff (mem_ball_self a.positive)
    exact c.smooth.errors hy ((c.jac a.one).hol _ hy) ((c.mom a.one).hol _ hy)
      a.ω (H := slice H) (V := slice (part H)) (fun _ => ⟨rfl,rfl⟩)
      (slice_diff dh) (slice_diff dv) rfl
      (dh.comp y (c.at_diff a.one hy)) (dv.comp y (c.at_diff a.one hy))
  have r := increase (c.winding_strip a.positive a.one b)
    (le_mul_of_one_le_left a.nonneg a.one)
  refine ⟨⟨a.valid c b,r,fun _ _ => rfl,fun _ hy => c.nz a.one hy,?_,
    fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    fun _ hy => (err _ hy).1,fun _ hy => (err _ hy).2⟩,
    mul_self_nonneg _,c.jac a.one,c.mom a.one,
    fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  intro y hy
  exact c.smooth.mixed hy ((c.jac a.one).hol y hy) ((c.mom a.one).hol y hy)
    (c.nz a.one hy)

theorem inner {z : Angles} (hz : z ∈ strip (a.s-4*a.δ)) :
    z ∈ strip (a.scale.s-a.scale.σ-a.scale.σ) :=
  smaller (show a.s-4*a.δ ≤ a.s-a.δ-a.δ by linarith [a.pos]) hz

theorem outer {z : Angles} (hz : z ∈ strip (a.s-4*a.δ)) : z ∈ strip a.s :=
  smaller (by linarith [a.pos]) hz

end Test

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
