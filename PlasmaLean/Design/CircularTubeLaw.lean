/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTubeAnalytic
public import PlasmaLean.Design.CircularTubeDet
public import PlasmaLean.Design.CircularTubeIdentity

/-! # Continuation of the real density law into the complex tube -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

variable {τ s r : ℝ} {E : Plane → Plane} {g : InvariantGraph τ s r E}
  {P : Angles → Angles} {q : Angles → ℂ}

theorem complex_transport (input : CircleInput τ s r E)
    (D : PreservedDensity (twistStep τ s E))
    (agree : ∀ x : Plane, P (embedPoint x) = embedPoint (twistStep τ s E x))
    (den : ∀ x : Plane, q (embedPoint x) = ((D.ρ x)⁻¹ : ℝ))
    (ap : ∀ x ∈ actionStrip, AnalyticAt ℂ P (embedPoint x))
    (aq : ∀ x ∈ actionStrip, AnalyticAt ℂ q (embedPoint x))
    (x : Plane) (hx : x ∈ actionStrip) (hy : twistStep τ s E x ∈ actionStrip) :
    ∀ᶠ z in 𝓝 (embedPoint x), (fderiv ℂ P z).det * q z = q (P z) := by
  have diff (u : Plane) (hu : u ∈ actionStrip) : DifferentiableAt ℝ (twistStep τ s E) u := by
    have de := (input.2.2.2.2.2.1 u hu).differentiableAt
    unfold twistStep
    fun_prop
  have a := ap x hx
  have b : AnalyticAt ℂ q (P (embedPoint x)) := by rw [agree]; exact aq _ hy
  have an : AnalyticAt ℂ (fun z => (fderiv ℂ P z).det * q z - q (P z)) (embedPoint x) :=
    ((det_analytic a).mul (aq x hx)).sub (b.comp a)
  have op : IsOpen actionStrip := isOpen_univ.prod isOpen_Ioo
  refine (real_identity an ?_).mono fun _ h => sub_eq_zero.mp h
  filter_upwards [op.eventually_mem hx,(diff x hx).continuousAt.eventually (op.eventually_mem hy)]
    with u hu hv
  rw [real_det (Eventually.of_forall agree) (ap u hu).differentiableAt (diff u hu),
    agree,den,den,← Complex.ofReal_mul,sub_eq_zero]
  apply congrArg Complex.ofReal
  have pu := D.positive _ hu
  have pv := D.positive _ hv
  field_simp
  nlinarith [D.invariant u hu hv]

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
