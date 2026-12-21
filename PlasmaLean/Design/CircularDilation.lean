/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularEdgeRatio

/-! # A two-pressure thermal balance after dilation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Heat

open Fusion DTPlasma Filter
open scoped Topology

def dilate (p : DTPlasma) (s : ℝ) : DTPlasma :=
  { p with n := p.n/s^2, V := p.V*s^6 }

def shell (W r : ℝ) : DTPlasma := { edge W with n := 1e22*r }

variable {V W r s : ℝ} {sv : ℝ → ℝ}

theorem scale_powers (p : DTPlasma) (T : ℝ) (sv : ℝ → ℝ) (ps : 0 < s) :
    pressure (dilate p s) T = pressure p T/s^2 ∧
    (dilate p s).bremsPower T = p.bremsPower T*s^2 ∧
    (dilate p s).alphaPower sv T = p.alphaPower sv T*s^2 ∧
    (dilate p s).fusionPower sv T = p.fusionPower sv T*s^2 := by
  unfold pressure dilate bremsPower alphaPower fusionPower
  dsimp
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp

theorem scale_pressures (V W r : ℝ) (ps : 0 < s) :
    pressure (dilate (core V) s) 10 = pressure (core V) 10/s^2 ∧
    pressure (dilate (shell W r) s) 0.1 = r*pressure (core V) 10/s^2 ∧
    (dilate (shell W r) s).bremsPower 0.1 = (edge (r^2*W)).bremsPower 0.1*s^2 := by
  refine ⟨(scale_powers _ _ id ps).1,?_,?_⟩
  · rw [(scale_powers _ _ id ps).1]
    unfold pressure shell edge core
    dsimp
    ring
  · rw [(scale_powers _ _ id ps).2.1]
    unfold bremsPower shell edge
    dsimp
    ring

theorem scale_physical (pv : 0 < V) (ps : 0 < s) : PhysicalPlasma (dilate (core V) s) := by
  have p := core_physical pv
  exact ⟨div_pos p.n_pos (sq_pos_of_pos ps),mul_pos pv (by positivity),p.fuel_pos,p.composition⟩

/-- All powers in watts. N and M are signed net cyclotron losses.
U is core-to-edge heat transfer, Z is outer thermal loss. -/
def ScaledSteady (sv : ℝ → ℝ) (V W r S s U Z N M d A B : ℝ) : Prop :=
  let C := dilate (core V) s
  let R := C.bremsPower 10
  let H := (dilate (shell W r) s).bremsPower 0.1
  let P := C.fusionPower sv 10
  let D := d*C.alphaPower sv 10
  PhysicalPlasma C ∧ pressure C 10 = pressure (core V) 10/s^2 ∧
  pressure (dilate (shell W r) s) 0.1 = r*pressure C 10 ∧
  0 < A ∧ 0 < B ∧ A+B < 0.2*R ∧ 4.79*R < P ∧
  D+A-R-U-N = 0 ∧ B+U-H-Z-M = 0 ∧
  P-D+R+H+Z+N+M = P+A+B ∧
  ∀ q : ℝ, q ≤ 4*(P+A+B)/(S*s^4) → q < 1e5 ∧ 300+q/5000 < 320

end PlasmaLean.Circular.Heat
