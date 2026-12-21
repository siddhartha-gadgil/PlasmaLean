/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellConstruction
public import PlasmaLean.Design.CircularTiltCritical

/-! # Magnetic action in straight coordinates on a displaced surface -/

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

open scoped RealInnerProductSpace

structure MarkedSeed (K B : Map3) (ω b : ℝ) where
  ak : AnalyticOnNhd ℝ K univ
  imm : ∀ z, Function.Injective (fderiv ℝ K z)
  kx : ∀ x y, K (x+2*π,y) = K (x,y)
  ku : ∀ x y, K (x,y+2*π) = K (x,y)
  F : Label
  c : ℝ
  af : AnalyticOnNhd ℝ F univ
  fx : ∀ x y, F (x+2*π,y) = F (x,y)+2*π*b
  fu : ∀ x y, F (x,y+2*π) = F (x,y)+2*π*c
  vel : ∀ z, ∃ a : ℝ, 0 < a ∧ fderiv ℝ K z (ω,1) = a • B z
  pot : ∀ z v, ⟪B z,fderiv ℝ K z v⟫ = fderiv ℝ F z v

namespace MarkedSeed
variable {K B : Map3} {ω b : ℝ} (h : MarkedSeed K B ω b)

def unmarked (e : b = 0) : ImmersedSeed K B ω :=
  ⟨h.ak,h.imm,h.kx,h.ku,h.F,h.c,h.af,fun x y => by simp [h.fx,e],h.fu,h.vel,h.pot⟩

theorem gradient : surfaceGrad K h.F = B := by
  funext z
  obtain ⟨a,ha,v⟩ := h.vel z
  exact (induced_velocity (h.imm z) v (h.pot z) ha).1

theorem action : 0 < b*ω+h.c := by
  obtain ⟨q,hq⟩ := CoilControl.tilt_critical h.af.contDiff
    (contDiff_fst : ContDiff ℝ 1 (Prod.fst : Plane → ℝ)) h.fx h.fu
    (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨a,pa,e⟩ := h.vel q
  have ne : B q ≠ 0 := by
    intro hz
    have eq : (ω,1) = (0 : Plane) := h.imm q (by simpa [hz] using e)
    simpa using congrArg Prod.snd eq
  have id := h.pot q (ω,1)
  rw [e,real_inner_smul_right,hq,(hasFDerivAt_fst (𝕜 := ℝ) (p := q)).fderiv] at id
  change a * ⟪B q,B q⟫ = b*ω+h.c*1 at id
  rw [mul_one] at id
  exact id ▸ mul_pos pa (real_inner_self_pos.mpr ne)

end MarkedSeed

end Persist

end PlasmaLean.Circular.Construction.Flow
