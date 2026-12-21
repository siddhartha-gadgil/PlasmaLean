/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistResidual

/-! # Uniform complex patches for an area preserving map near a periodic graph -/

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

open RotationSeries

variable {S : Set Plane} {T : Plane → Plane} {ρ : Plane → ℝ}
  {P : Angles → Angles} {q : Angles → ℂ} {Y : ℝ → Plane} {X : ℂ → Angles} {Ω : ℝ}

structure HolPatch (S : Set Plane) (T : Plane → Plane) (ρ : Plane → ℝ)
    (P : Angles → Angles) (q : Angles → ℂ) : Prop where
  ret : ∀ z, P (z+((2*π,0):Angles)) = P z + ((2*π,0):Angles)
  den : Function.Periodic q ((2*π,0):Angles)
  agree : ∀ x, P (embedPoint x) = embedPoint (T x)
  real : ∀ x, q (embedPoint x) = ((ρ x)⁻¹ : ℝ)
  ap : ∀ x ∈ S, AnalyticAt ℂ P (embedPoint x)
  loc : ∀ x ∈ S, ∃ B : ℝ, ∀ᶠ z in 𝓝 (embedPoint x), Patch P q z B

theorem hol_patch (op : IsOpen S) (atT : AnalyticOnNhd ℝ T S)
    (deg : ∀ y, T (y+((2*π,0):Plane)) = T y + ((2*π,0):Plane))
    (area : Preserves S T ρ) : ∃ P q, HolPatch S T ρ P q := by
  obtain ⟨P,ret,agree,an⟩ := hol_return deg
  have per : Function.Periodic (fun x => (ρ x)⁻¹) ((2*π,0):Plane) :=
    fun x => congrArg Inv.inv (area.1 x)
  obtain ⟨q,den,real,aq⟩ := scalar_extension _ per
  have ap (x) (hx : x ∈ S) := an x (atT x hx)
  have a (x) (hx : x ∈ S ∪ T '' S) : AnalyticAt ℂ q (embedPoint x) := by
    obtain ⟨c,p⟩ := area.2.2.2.2.1 x hx
    exact aq _ (c.inv p.ne')
  refine ⟨P,q,ret,den,agree,real,ap,fun x hx =>
    local_patch (ap x hx) (a x (Or.inl hx)) ?_ (hol_law op atT area agree real ap a x hx)⟩
  rw [real]
  exact_mod_cast inv_ne_zero (area.2.2.2.2.1 x (Or.inl hx)).2.ne'

end Persist

end PlasmaLean.Circular.Construction.Flow
