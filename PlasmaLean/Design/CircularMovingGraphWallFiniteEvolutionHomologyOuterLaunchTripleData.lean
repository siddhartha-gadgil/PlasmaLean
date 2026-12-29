/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchEnvelopeAverage

/-! # A rigid-motion invariant test using three material labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

namespace Triple

open Envelope

abbrev Labels := Space × Space × Space
abbrev Probe := Space × Space

variable {D : Set Space} {P : Space ≃ₜ Space} {Q : ℝ → Space ≃ₜ Space}
    {x y : Space} {v : Labels} {z : Probe} {t : ℝ}



def domain (D : Set Space) := D ×ˢ D ×ˢ D

def cost (Q : ℝ → Space ≃ₜ Space) (t : ℝ) (z x y : Space) :=
  ‖Q t x - Q t y - z‖^2

def rate (Q : ℝ → Space ≃ₜ Space) (t : ℝ) (z x y : Space) :=
  2 * ⟪Q t x - Q t y - z,Material.velocity Q t x - Material.velocity Q t y⟫

def change (Q : ℝ → Space ≃ₜ Space) (t : ℝ) (z x y : Space) :=
  2 * (⟪Q t x - Q t y - z,acceleration Q t x - acceleration Q t y⟫ +
    ‖Material.velocity Q t x - Material.velocity Q t y‖^2)

def sum (f : ℝ → Space → Space → Space → ℝ) (t : ℝ) (z : Probe) (x : Labels) :=
  f t z.1 x.1 x.2.2 + f t z.2 x.2.1 x.2.2

theorem derivative (c : Regular Q) (t : ℝ) (z x y : Space) :
    HasDerivAt (fun s => cost Q s z x y) (rate Q t z x y) t :=
  (((rate_R c t x).sub (rate_R c t y)).sub_const z).norm_sq

theorem second (c : Regular Q) (t : ℝ) (z x y : Space) :
    HasDerivAt (fun s => rate Q s z x y) (change Q t z x y) t := by
  have d := ((rate_R c t x).sub (rate_R c t y)).sub_const z
  have e := (rate_velocity c t x).sub (rate_velocity c t y)
  simpa only [Pi.sub_apply,real_inner_self_eq_norm_sq] using! ((d.inner ℝ e).const_mul 2)

theorem gain (a : EqOn (acceleration Q 0) 0 D) (h : v ∈ domain D) (z : Probe) :
    sum (change Q) 0 z v =
      2 * ‖Material.velocity Q 0 v.1 - Material.velocity Q 0 v.2.2‖^2 +
      2 * ‖Material.velocity Q 0 v.2.1 - Material.velocity Q 0 v.2.2‖^2 := by
  simp only [sum,change,a h.1,a h.2.1,a h.2.2,Pi.zero_apply,sub_self,inner_zero_right,zero_add]

theorem family (k : IsCompact D) (b : D.Nonempty) (c : Regular Q)
    (a : EqOn (acceleration Q 0) 0 D) :
    Family (domain D) (sum (cost Q)) (sum (rate Q)) (sum (change Q)) := by
  obtain ⟨x,hx⟩ := b
  have m : Continuous (fun p : ℝ × Space => Q p.1 p.2) := c.continuous
  have l : Continuous (fun p : ℝ × Space => Material.velocity Q p.1 p.2) :=
    (smooth_velocity c).continuous
  have e : Continuous (fun p : ℝ × Space => acceleration Q p.1 p.2) :=
    continuous_acceleration c
  let M := fun p : ℝ × Space => Q p.1 p.2
  let L := Function.uncurry (Material.velocity Q)
  let E := Function.uncurry (acceleration Q)
  have m₀ : Continuous M := m
  have l₀ : Continuous L := l
  have e₀ : Continuous E := e
  refine ⟨k.prod (k.prod k),⟨(x,x,x),hx,hx,hx⟩,?_,?_,?_,?_,?_,?_⟩
  · change Continuous (fun p : ℝ × Probe × Labels =>
      ‖M (p.1,p.2.2.1) - M (p.1,p.2.2.2.2) - p.2.1.1‖^2 +
      ‖M (p.1,p.2.2.2.1) - M (p.1,p.2.2.2.2) - p.2.1.2‖^2)
    fun_prop
  · change Continuous (fun p : ℝ × Probe × Labels =>
      2 * ⟪M (p.1,p.2.2.1) - M (p.1,p.2.2.2.2) - p.2.1.1,
        L (p.1,p.2.2.1) - L (p.1,p.2.2.2.2)⟫ +
      2 * ⟪M (p.1,p.2.2.2.1) - M (p.1,p.2.2.2.2) - p.2.1.2,
        L (p.1,p.2.2.2.1) - L (p.1,p.2.2.2.2)⟫)
    fun_prop
  · change Continuous (fun p : ℝ × Probe × Labels =>
      2 * (⟪M (p.1,p.2.2.1) - M (p.1,p.2.2.2.2) - p.2.1.1,
        E (p.1,p.2.2.1) - E (p.1,p.2.2.2.2)⟫ +
        ‖L (p.1,p.2.2.1) - L (p.1,p.2.2.2.2)‖^2) +
      2 * (⟪M (p.1,p.2.2.2.1) - M (p.1,p.2.2.2.2) - p.2.1.2,
        E (p.1,p.2.2.2.1) - E (p.1,p.2.2.2.2)⟫ +
        ‖L (p.1,p.2.2.2.1) - L (p.1,p.2.2.2.2)‖^2))
    fun_prop
  · exact fun t z x => (derivative c t z.1 x.1 x.2.2).add (derivative c t z.2 x.2.1 x.2.2)
  · exact fun t z x => (second c t z.1 x.1 x.2.2).add (second c t z.2 x.2.1 x.2.2)
  intro z v hv
  rw [gain a hv]
  positivity

end Triple

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
