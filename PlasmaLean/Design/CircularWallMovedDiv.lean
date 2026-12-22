/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallReferenceShellEndpoints

/-! # Weak divergence on a moved vacuum shell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


open PhaseData Stress

theorem moved_div (Φ : Space ≃ₜ Space) {R z S w A c B d : ℝ → ℝ → ℝ}
    {U : Set Space} {Y : Space → Space}
    (ci : IsCompact (closure (core R z))) (co : IsCompact (closure (core S w)))
    (nest : closure (core R z) ⊆ core S w)
    (ri : range (torusMap R z) ⊆ closure (core S w) \ core R z)
    (ro : range (torusMap S w) ⊆ closure (core S w) \ core R z)
    (i : EmbeddedTorus A c) (o : EmbeddedTorus B d)
    (mi : Φ '' core R z = core A c) (mo : Φ '' core S w = core B d)
    (ei : Φ '' range (torusMap R z) = range (torusMap A c))
    (eo : Φ '' range (torusMap S w) = range (torusMap B d))
    (op : IsOpen U) (sub : Φ '' (closure (core S w) \ core R z) ⊆ U)
    (sm : ContDiffOn ℝ 1 Y U) (zero : ∀ x ∈ U, fieldDiv Y x = 0)
    (ti : TangentTrace A c Y) (to' : TangentTrace B d Y) :
    ∀ ψ : Space → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ y in Φ '' (closure (core S w) \ core R z), fderiv ℝ ψ y (Y y)) = 0 := by
  have oi : IsOpen (core A c) :=
    i.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have oo : IsOpen (core B d) :=
    o.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have moved : Φ '' (closure (core S w) \ core R z) = closure (core B d) \ core A c := by
    rw [Set.image_sdiff Φ.injective,Φ.image_closure,mi,mo]
  rw [moved] at sub ⊢
  refine shell_div i o oi oo ?_ ?_ ?_ ?_ ?_ op sub sm zero ti to'
  · rw [← mi,← Φ.image_closure]
    exact ci.image Φ.continuous
  · rw [← mo,← Φ.image_closure]
    exact co.image Φ.continuous
  · rw [← mi,← Φ.image_closure,← mo]
    exact image_mono nest
  · rw [← ei,← moved]
    exact image_mono ri
  · rw [← eo,← moved]
    exact image_mono ro

end PlasmaLean.Circular.Construction.Flow.Persist
