/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import PlasmaLean.Design.CircularGraphCollar
public import PlasmaLean.Design.CircularDensityPrimitive
public import PlasmaLean.Design.CircularPeriodicPotential

/-! # Exactness of the return on the cylinder about an invariant graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

def CollarExact {T : Plane → Plane} (D : PreservedDensity T) : Prop :=
  MapsTo T graphCollar actionStrip ∧
    ∃ B S : Plane → ℝ, Function.Periodic B ((2*π,0) : Plane) ∧
      (∀ x ∈ actionStrip, DifferentiableAt ℝ B x ∧ fderiv ℝ B x (0,1) = D.ρ x) ∧
      ∀ x ∈ graphCollar, HasFDerivAt S (pullForm T B x) x ∧ S (x + ((2*π,0) : Plane)) = S x

theorem InvariantGraph.exact_collar {τ s r : ℝ} {E : Plane → Plane}
    (g : InvariantGraph τ s r E) (h : CircleInput τ s r E) (small : s^2 * |τ| < 1/4)
    (D : PreservedDensity (twistStep τ s E)) : CollarExact D := by
  let T := twistStep τ s E
  obtain ⟨B,per,db⟩ := D.primitive
  have closed (x : Plane) (hx : x ∈ graphCollar) :
      DifferentiableAt ℝ (pullForm T B) x ∧
        ∀ a b, fderiv ℝ (pullForm T B) x a b = fderiv ℝ (pullForm T B) x b a := by
    have mx := collar_sub hx
    have my : T x ∈ actionStrip := h.collar small hx
    have ae := (h.2.2.2.2.2.1 x mx).contDiffAt (n := 2)
    have ct : ContDiffAt ℝ 2 T x := by unfold T twistStep; fun_prop
    apply pullForm_closed ct (db x mx).1 (db _ my).1
    rw [(db x mx).2,(db _ my).2]
    exact D.invariant x mx my
  obtain ⟨S,d⟩ := collar_convex.exists_forall_hasFDerivAt_of_fderiv_symmetric collar_open
    (ω := pullForm T B) (fun x hx => (closed x hx).1.differentiableWithinAt)
    (fun x hx => (closed x hx).2)
  have mem := g.mem_collar h.2.2.1
  have zero : S (g.X 0 + ((2*π,0) : Plane)) = S (g.X 0) := by
    apply g.period_zero B per (fun t => (db _ (collar_sub (mem t))).1.continuousAt)
    intro t
    have chain := (d _ (mem t)).comp_hasDerivAt (f := g.X) t
      ((g.smooth.differentiable (by norm_num) t).hasDerivAt)
    have rot : T (g.X t) = g.X (t+shift τ s r) := g.equation t
    change HasDerivAt (S ∘ g.X) (B (T (g.X t)) * (g.linear t (deriv g.X t)).1 -
      B (g.X t) * (deriv g.X t).1) t at chain
    rw [rot,g.tangent h,g.tangent_fst,g.tangent_fst] at chain
    exact chain
  have add (x : Plane) (hx : x ∈ graphCollar) : x + ((2*π,0) : Plane) ∈ graphCollar :=
    ⟨trivial,by simpa using hx.2⟩
  have p := periodic_potential collar_convex add (pullForm_period h.shift_period per) d (mem 0) zero
  exact ⟨h.collar small,B,S,per,db,fun x hx => ⟨d x hx,p x hx⟩⟩

end PlasmaLean.Circular.Construction.Flow
