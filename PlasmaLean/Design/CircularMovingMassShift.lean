/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingMagneticEnergy
public import PlasmaLean.Design.CircularMovingPairingProduct

/-! # The order zero shift giving magnetic energy plus displacement mass -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Real Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum
open scoped RealInnerProductSpace
open Newton



def massShift (i : CurvedFace) (g : Label) : Label := fun q => (1 - i.jump q) * g q

theorem massShift_work (i : CurvedFace) {h g : Label} (ch : Continuous h) (cg : Continuous g) :
    weightedRow i h (massShift i g) = weightedRow i h g - normalWork i h g := by
  have ca : Continuous i.area := jac_cont i.toClockFace
  have cj := (ca.mul i.jump_cont).mul (ch.mul cg)
  erw [weightedRow,weightedRow,normalWork,cell_eq cj,
    ← integral_sub (cell_integrable ((ca.mul ch).mul cg)) (cell_integrable cj)]
  apply integral_congr_ae
  filter_upwards with q
  simp only [massShift,Pi.mul_apply]
  ring

theorem massShift_symm (i : CurvedFace) {h g : Label} (ch : Continuous h) (cg : Continuous g) :
    weightedRow i h (massShift i g) = weightedRow i g (massShift i h) := by
  rw [massShift_work i ch cg,massShift_work i cg ch,weightedRow_comm i h g]
  unfold normalWork
  simp_rw [mul_comm (h _) (g _)]

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {i o : CurvedFace}

def totalEnergy {h k g l : Label} (a : ShapeDerivative i o h k) (b : ShapeDerivative i o g l) :=
  b.magnetic a + weightedRow i h g + weightedRow o k l

theorem shifted_energy
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (L M : X →L[ℝ] Y)
    (h k : X → Label) (r s : Y → Label)
    (ch : ∀ x, Continuous (h x)) (ck : ∀ x, Continuous (k x))
    (scale : ℝ)
    (area : ∀ x y, B x y = scale * (weightedRow i (h x) (r y) + weightedRow o (k x) (s y)))
    (a : ∀ x, ShapeDerivative i o (h x) (k x))
    (rows : ∀ x, r (L x) = shapeRow i (h x) (a x).innerSide.Y (a x).shell.Y ∧
      s (L x) = shapeRow o (k x) (a x).shell.Y (a x).outside.Y)
    (shift : ∀ x, r (M x) = massShift i (h x) ∧ s (M x) = massShift o (k x))
    (x z : X) : B x ((L - M) z) = -scale * totalEnergy (a x) (a z) := by
  rw [sub_apply,map_sub,area,area,(rows z).1,(rows z).2,
    (shift z).1,(shift z).2,massShift_work i (ch x) (ch z),massShift_work o (ck x) (ck z),
    weighted_shape i (ch x) (ch z) (a z).innerSide.cy.continuous (a z).shell.cy.continuous,
    weighted_shape o (ck x) (ck z) (a z).shell.cy.continuous (a z).outside.cy.continuous]
  have e := (a x).pairing_energy (a z) oi oo axis ci co nest
  unfold ShapeDerivative.pairing at e
  rw [e,totalEnergy]
  ring

end PlasmaLean.Circular.CoilControl.SmoothBoundary
