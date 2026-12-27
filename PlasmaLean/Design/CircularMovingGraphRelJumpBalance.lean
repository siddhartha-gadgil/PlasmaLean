/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelJumpLocal
public import PlasmaLean.Design.CircularMovingGraphRelMildUnique

/-! # Angular dissipation for mild transport solutions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.RelJump
open Fields MeasureTheory Set Filter Topology WaveZone Bath Burn.Rel.Mild
open scoped ENNReal RealInnerProductSpace NNReal

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {U : ℝ → ℝ → X →ₗᵢ[ℝ] X} {F : ℝ → X → X}
  {T ρ : ℝ} {K : ℝ≥0} {x₀ : X} {f : ℝ → X}

theorem balance (e : Solves U ρ F x₀ T f) (b : Gain F K T) (g : Streaming U)
    (p : 0 ≤ T) :
    (∫ t in (0:ℝ)..T, 2 * ⟪F t (f t) - ρ • f t,f t⟫) = ‖f T‖ ^ 2 - ‖x₀‖ ^ 2 := by
  let y := fun t => carry U ρ t 0 (f t)
  let J := fun t => moving U ρ F t (y t)
  let z := fun t => x₀ + ∫ s in (0:ℝ)..t, J s
  let q := fun t => Real.exp (-ρ*t) • z t
  have c : Continuous J := (b.moving g ρ).along (e.path b g).cont
  have idz (t) (h : t ∈ Icc 0 T) : z t = y t := by
    have r := (e.path b g).equation t h
    rw [ODE.picard_apply] at r
    exact r.symm
  have esc (t : ℝ) (x : X) :
      Real.exp (-ρ*t) • carry U ρ t 0 x = U t 0 x := by
    rw [carried,smul_smul,survival,← Real.exp_add,sub_zero,neg_mul,neg_add_cancel,
      Real.exp_zero,one_smul]
  have iq (t) (h : t ∈ Icc 0 T) : q t = U t 0 (f t) := by
    unfold q
    rw [idz t h]
    exact esc t _
  have d (t) (h : t ∈ uIcc 0 T) :
      HasDerivAt (fun s => ‖q s‖ ^ 2) (2 * ⟪F t (f t) - ρ • f t,f t⟫) t := by
    rw [uIcc_of_le p] at h
    have dz : HasDerivAt z (J t) t := (intervalIntegral.integral_hasDerivAt_right
      (c.intervalIntegrable 0 t) c.stronglyMeasurable.stronglyMeasurableAtFilter
      c.continuousAt).const_add x₀
    have dq : HasDerivAt q (U t 0 (F t (f t) - ρ • f t)) t := by
      have a := (((hasDerivAt_id' t).const_mul (-ρ)).exp).smul dz
      have j : J t = carry U ρ t 0 (F t (f t)) := by
        unfold J moving y
        rw [g.carry_chain,g.carry_unit]
      rw [j,esc,mul_one,mul_comm (Real.exp _),mul_smul,idz t h] at a
      unfold y at a
      rw [esc,neg_smul,← sub_eq_add_neg,← map_smul,← map_sub] at a
      exact a
    have a := dq.norm_sq
    rw [iq t h,LinearIsometry.inner_map_map,real_inner_comm] at a
    exact a
  have cc : Continuous (fun t => 2 * ⟪F t (f t) - ρ • f t,f t⟫) :=
    continuous_const.mul (((b.along e.cont).sub (continuous_const.smul e.cont)).inner e.cont)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (cc.intervalIntegrable ..),
    iq T ⟨p,le_rfl⟩,iq 0 ⟨le_rfl,p⟩,LinearIsometry.norm_map,LinearIsometry.norm_map,e.initial g p]

namespace Law
variable {P : Type} [MeasurableSpace P] {μ : Measure P} [SFinite μ] (Y : Law μ)
    {U : ℝ → ℝ → PhaseL2 μ →ₗᵢ[ℝ] PhaseL2 μ}
    {F : ℝ → PhaseL2 μ → PhaseL2 μ} {x₀ : PhaseL2 μ} {f : ℝ → PhaseL2 μ}

def loss (δ : ℝ) (x : PhaseL2 μ) : ℝ := -⟪Y.generator 2 δ x,x⟫

theorem loss_cont (δ : ℝ) (c : Continuous f) : Continuous (fun t => Y.loss δ (f t)) :=
  (((Y.generator 2 δ).continuous.comp c).inner c).neg

theorem budget (δ : ℝ) (e : Solves U ρ F x₀ T f) (b : Gain F K T) (g : Streaming U)
    (p : 0 ≤ T) {S : ℝ → PhaseL2 μ} (c : Continuous S)
    (h : ∀ t ∈ Icc 0 T, F t (f t) - ρ • f t = Y.generator 2 δ (f t) + S t) :
    ‖f T‖ ^ 2 + 2 * (∫ t in (0:ℝ)..T, Y.loss δ (f t)) =
      ‖x₀‖ ^ 2 + 2 * (∫ t in (0:ℝ)..T, ⟪S t,f t⟫) := by
  have r := balance e b g p
  have a : (∫ t in (0:ℝ)..T, 2 * ⟪F t (f t) - ρ • f t,f t⟫) =
      ∫ t in (0:ℝ)..T, 2 * (⟪S t,f t⟫ - Y.loss δ (f t)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le p] at ht
    dsimp only
    rw [h t ht,inner_add_left,loss,sub_neg_eq_add,add_comm]
  rw [a,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((c.inner e.cont).intervalIntegrable ..)
      ((Y.loss_cont δ e.cont).intervalIntegrable ..)] at r
  linarith

end Law

end PlasmaLean.Circular.Construction.Flow.Persist.RelJump
