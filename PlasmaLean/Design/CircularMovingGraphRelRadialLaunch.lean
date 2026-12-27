/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRadialFuel

/-! # Neutral physical launch with zero current and exact scalar pressure -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {θ c q t : ℝ} {u v : ℝ → Space → ℝ}
    (ht : θ ∈ Icc (15:ℝ) 15.01)
    (d : Depletion (law ht) (law ht) q 10 (kernel c θ) u v)

/-- The initial mixture parameter is strictly inside the calibrated interval. -/
theorem initial_mix (a : Launch (law ht) (capped θ)) :
    48-launchFuel ht ∈ Icc (13:ℝ) 31 := by
  obtain ⟨l,r⟩ := (launch_bounds ht a).1
  constructor <;> linarith only [l,r]

include d

/-- The sum of the two actual pressure tensors is isotropic, with scalar
coefficient determined by the survivor pressure inventory at this time. -/
theorem fuel_stress (h : t ∈ Icc (0:ℝ) 10) (x y : Space) :
    stress (survivorLaw ht Bosch.D u t) Collision.D x y +
      stress (survivorLaw ht Bosch.Tm v t) Collision.T x y =
    2/3*survivorU ht u v t*⟪x,y⟫ := by
  obtain ⟨f,g⟩ := fuel_laws ht d h
  rw [f.tensor,g.tensor,survivorU]
  ring

/-- Calibration and the ODE initial data give each fuel half the initial
electron abundance and the two fuels their exact combined pressure. -/
theorem initial_ions :
    (survivorLaw ht Bosch.D u 0).real univ = 1/2 ∧
    (survivorLaw ht Bosch.Tm v 0).real univ = 1/2 ∧
    survivorU ht u v 0 = launchFuel ht := by
  have h : (0:ℝ) ∈ Icc 0 10 := by norm_num
  have a := (survivor_readout ht (by norm_num [Bosch.D] : 0 < Bosch.D)
    Collision.masses.1 (d.du 0 h).1 (d.fraction h)).1
  have b := (survivor_readout ht (by norm_num [Bosch.Tm] : 0 < Bosch.Tm)
    Collision.masses.2.1 (d.dv 0 h).1 (d.flip.fraction h)).1
  rw [a,b,fuel_residual ht d h,intervalIntegral.integral_same,sub_zero]
  simp only [fuelCount,d.init₁,d.init₂,integral_const,probReal_univ,one_smul,and_self]

/-- At launch the only populated charged species are the two singly charged
fuels and the electron mixture. In units per initial electron the charge and
current vanish and the pressure tensor is 32 keV times the Euclidean metric.
Multiplication by the electron number density and joules per keV converts it
to the physical pressure tensor. -/
theorem launch_tensor (a : Launch (law ht) (capped θ)) (p : Calibrated) :
    let D := survivorLaw ht Bosch.D u 0
    let T := survivorLaw ht Bosch.Tm v 0
    let E := (p.blend (initial_mix ht a)).law
    let m := restEnergy Bosch.electron
    D.real univ + T.real univ - E.real univ = 0 ∧
    (∫ x, Profile.speedVector Collision.D x ∂D) +
      (∫ x, Profile.speedVector Collision.T x ∂T) -
      (∫ x, Profile.speedVector m x ∂E) = 0 ∧
    ∀ x y : Space, stress D Collision.D x y + stress T Collision.T x y +
      stress E m x y = 32*⟪x,y⟫ := by
  have h : (0:ℝ) ∈ Icc 0 10 := by norm_num
  obtain ⟨f,g⟩ := fuel_laws ht d h
  have e := (calibrated_laws p (initial_mix ht a)).2
  obtain ⟨i,j,w⟩ := initial_ions ht d
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [i,j,probReal_univ]
    norm_num
  · rw [f.current,g.current,e.current,zero_add,sub_self]
  · intro x y
    rw [fuel_stress ht d h x y,e.tensor,w]
    ring

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
