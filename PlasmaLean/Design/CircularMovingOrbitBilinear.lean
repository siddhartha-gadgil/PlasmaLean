/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingEntryDecay

/-! # Bilinearity of the orbit energy for arbitrary choices of shape solutions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Fields Real MeasureTheory
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
namespace Persist
open CurvedFace CoilControl.SmoothBoundary CoilControl PhaseData
namespace Frequency

private def rowFunctional (i : CurvedFace) {s : ℕ} (hs : 4 ≤ s)
    (r : Label) (cr : Continuous r) : ScalarModes →ₗ[ℝ] ℝ where
  toFun x := weightedRow i (synthesis s x) r
  map_add' x y := by
    have ca : Continuous i.area := jac_cont i.toClockFace
    have ig (z : ScalarModes) := cell_integrable ((ca.mul (synthesis_continuous hs z)).mul cr)
    have e : synthesis s (x+y) = synthesis s x + synthesis s y :=
      funext fun q => (evaluate hs q).map_add x y
    simp only [weightedRow,e,Pi.add_apply,mul_add,add_mul]
    exact integral_add (ig x) (ig y)
  map_smul' c x := by
    have e : synthesis s (c • x) = c • synthesis s x :=
      funext fun q => (evaluate hs q).map_smul c x
    simp only [weightedRow,e,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with q
    ring

/-- Reciprocity transfers linearity of the work in the imposed displacement
to both slots, independently of how harmonic representatives were selected. -/
theorem orbit_bilinear (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    {s : ℕ} (hs : 4 ≤ s)
    (shape : ∀ x : SurfacePair, ShapeDerivative i o (synthesis s x.1) (synthesis s x.2)) :
    ∃ A : SurfacePair →ₗ[ℝ] SurfacePair →ₗ[ℝ] ℝ, ∀ x y, A x y = totalEnergy (shape x) (shape y) := by
  have cs := synthesis_continuous hs
  have cm (j : CurvedFace) (x : ScalarModes) : Continuous (massShift j (synthesis s x)) :=
    (continuous_const.sub j.jump_cont).mul (cs x)
  have cr (j : CurvedFace) (x : ScalarModes) {X Y : Space → Space}
      (cx : Continuous X) (cy : Continuous Y) :
      Continuous (shapeRow j (synthesis s x) X Y) :=
    (((cy.comp j.ak.continuous).inner j.ay.continuous).sub
      ((cx.comp j.ak.continuous).inner j.ax.continuous)).sub (j.jump_cont.mul (cs x))
  have left (y : SurfacePair) : ∃ L : SurfacePair →ₗ[ℝ] ℝ,
      ∀ x, L x = totalEnergy (shape x) (shape y) := by
    refine ⟨((rowFunctional i hs _ (cm i y.1)).coprod (rowFunctional o hs _ (cm o y.2))) -
      ((rowFunctional i hs _ (cr i y.1 (shape y).innerSide.cy.continuous
        (shape y).shell.cy.continuous)).coprod (rowFunctional o hs _
        (cr o y.2 (shape y).shell.cy.continuous (shape y).outside.cy.continuous))), ?_⟩
    intro x
    simp only [LinearMap.sub_apply,LinearMap.coprod_apply,rowFunctional,LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [massShift_work i (cs x.1) (cs y.1),massShift_work o (cs x.2) (cs y.2),
      weighted_shape i (cs x.1) (cs y.1) (shape y).innerSide.cy.continuous
        (shape y).shell.cy.continuous,
      weighted_shape o (cs x.2) (cs y.2) (shape y).shell.cy.continuous
        (shape y).outside.cy.continuous]
    have e := (shape x).pairing_energy (shape y) oi oo axis ci co nest
    unfold ShapeDerivative.pairing at e
    rw [e,totalEnergy]
    ring
  have sym (x y : SurfacePair) :
      totalEnergy (shape x) (shape y) = totalEnergy (shape y) (shape x) := by
    unfold totalEnergy ShapeDerivative.magnetic
    rw [weightedRow_comm i, weightedRow_comm o]
    simp_rw [real_inner_comm ((shape y).innerSide.Y _) ((shape x).innerSide.Y _),
      real_inner_comm ((shape y).shell.Y _) ((shape x).shell.Y _),
      real_inner_comm ((shape y).outside.Y _) ((shape x).outside.Y _)]
  choose L hv using left
  refine ⟨LinearMap.mk₂ ℝ (fun x y => totalEnergy (shape x) (shape y)) ?_ ?_ ?_ ?_,fun _ _ => rfl⟩
  · intro x z y
    rw [← hv y,← hv y,← hv y,map_add]
  · intro c x y
    rw [← hv y,← hv y,map_smul]
  · intro x y z
    rw [sym x,sym x y,sym x z,← hv x,← hv x,← hv x,map_add]
  · intro c x y
    rw [sym x,sym x y,← hv x,← hv x,map_smul]

end Frequency
end Persist
end PlasmaLean.Circular.Construction.Flow
