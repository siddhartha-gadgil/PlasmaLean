/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRecoverShape
public import PlasmaLean.Design.CircularMovingGraphLocalStack

/-! # Eulerian weak response from the actual graph metric -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

def WeakDatum (U : Set Space) (work : (Space → Space) → ℝ) (z : gradientSpace U) :=
  ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    (∫ x in U, ⟪z.val x,gradient φ x⟫) = work (gradient φ)

theorem WeakDatum.rep {work : (Space → Space) → ℝ} {z : gradientSpace U}
    (d : WeakDatum U work z) (e : z.val =ᵐ[volume.restrict U] B)
    (φ : Space → ℝ) (c : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    (∫ x in U, ⟪B x,gradient φ x⟫) = work (gradient φ) :=
  (integral_congr_ae (e.mono fun x hx => congrArg (fun v => ⟪v,gradient φ x⟫) hx.symm)).trans
    (d φ c k)

/-- The energy representative is unique, so the choice of ambient extension
cannot change the weak linearized field for a given boundary work. -/
theorem WeakDatum.unique {work : (Space → Space) → ℝ} {z w : gradientSpace U}
    (d : WeakDatum U work z) (e : WeakDatum U work w) : z = w := by
  have h (v : gradientSpace U) (p : WeakDatum U work v) (u : potentials) :
      ⟪v,testMap U u⟫ = work (gradient u.val) := by
    change ⟪v.val,(testVector U u).val⟫ = _
    rw [L2.inner_def,← p _ (test_regularity u).1 (test_regularity u).2]
    apply integral_congr_ae
    filter_upwards [testVector_ae U u] with x hx
    rw [hx]
  apply ext_inner_right ℝ
  exact (testMap_dense U).equalizer (continuous_const.inner continuous_id)
    (continuous_const.inner continuous_id) (funext fun u => (h z d u).trans (h w e u).symm) |>
    congrFun

theorem response_shape {s : ℕ} (hs : 6 ≤ s) {i o : CurvedFace}
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    {D : SurfacePair →ₗ[ℝ] (Space → Space)} {F G H : Space → Space}
    (r0 : Responds D (core i.R i.z) F (fun t => shapeWork i i.X (synthesis s t.1)))
    (r1 : Responds D (core o.R o.z \ core i.R i.z) G (fun t Y => shapeWork o o.X (synthesis s t.2) Y - shapeWork i i.Y (synthesis s t.1) Y))
    (r2 : Responds D (core o.R o.z)ᶜ H (fun t Y => -shapeWork o o.Y (synthesis s t.2) Y))
    (t : SurfacePair) :
    ∃ (z0 : gradientSpace (core i.R i.z))
      (z1 : gradientSpace (core o.R o.z \ core i.R i.z))
      (z2 : gradientSpace (core o.R o.z)ᶜ),
      WeakDatum _ ((fun (t : SurfacePair) => shapeWork i i.X (synthesis s t.1)) t) z0 ∧
      WeakDatum _ ((fun (t : SurfacePair) Y => shapeWork o o.X (synthesis s t.2) Y - shapeWork i i.Y (synthesis s t.1) Y) t) z1 ∧
      WeakDatum _ ((fun (t : SurfacePair) Y => -shapeWork o o.Y (synthesis s t.2) Y) t) z2 ∧
      ∀ (a : HarmonicSide (closure (core i.R i.z)))
        (b : HarmonicSide (closure (core o.R o.z) \ core i.R i.z))
        (d : HarmonicSide (core o.R o.z)ᶜ),
        (z0.val =ᵐ[volume.restrict (core i.R i.z)] a.Y) →
        (z1.val =ᵐ[volume.restrict (core o.R o.z \ core i.R i.z)] b.Y) →
        (z2.val =ᵐ[volume.restrict (core o.R o.z)ᶜ] d.Y) →
        Nonempty (ShapeDerivative i o (synthesis s t.1) (synthesis s t.2)) := by
  obtain ⟨_,_,_,_,p0⟩ := r0
  obtain ⟨z0,_,e0⟩ := p0 t
  obtain ⟨_,_,_,_,p1⟩ := r1
  obtain ⟨z1,_,e1⟩ := p1 t
  obtain ⟨_,_,_,_,p2⟩ := r2
  obtain ⟨z2,_,e2⟩ := p2 t
  refine ⟨z0,z1,z2,e0,e1,e2,?_⟩
  intro a b d ha hb hd
  have finite := (Lp.memLp z2.val).ae_eq hd
  exact ⟨ShapeDerivative.of_weak oi oo axis ci co nest
    (synthesis_smooth (m := 2) hs t.1) (synthesis_periodic t.1)
    (synthesis_smooth (m := 2) hs t.2) (synthesis_periodic t.2)
    a b d finite (WeakDatum.rep e0 ha) (WeakDatum.rep (work := ((fun (t : SurfacePair) Y => shapeWork o o.X (synthesis s t.2) Y - shapeWork i i.Y (synthesis s t.1) Y) t)) e1 hb) (WeakDatum.rep (work := ((fun (t : SurfacePair) Y => -shapeWork o o.Y (synthesis s t.2) Y) t)) e2 hd)⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
