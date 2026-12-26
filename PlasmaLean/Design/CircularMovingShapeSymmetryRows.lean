/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingShapeSymmetryPair

/-! # Area-weighted symmetry from the pointwise two-face derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Real Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum
open scoped RealInnerProductSpace



/-- Magnetic pressure row before the common scalar normalization. -/
def shapeRow (i : CurvedFace) (g : AnglePoint → ℝ) (X Y : Space → Space) (q : AnglePoint) :=
  ⟪Y (i.toTestFace.map q),i.Y (i.toTestFace.map q)⟫ -
  ⟪X (i.toTestFace.map q),i.X (i.toTestFace.map q)⟫ - i.jump q * g q

def weightedRow (i : CurvedFace) (h r : AnglePoint → ℝ) :=
  ∫ q, i.area q * h q * r q ∂cellMeasure

theorem weighted_shape (i : CurvedFace) {h g : AnglePoint → ℝ}
    (ch : Continuous h) (cg : Continuous g) {X Y : Space → Space}
    (cx : Continuous X) (cy : Continuous Y) :
    weightedRow i h (shapeRow i g X Y) =
      shapeWork i i.Y h Y - shapeWork i i.X h X - normalWork i h g := by
  have ca : Continuous i.area := jac_cont i.toClockFace
  have ci : Continuous (fun q =>
      i.area q * h q * ⟪X (i.toTestFace.map q),i.X (i.toTestFace.map q)⟫) :=
    (ca.mul ch).mul ((cx.comp i.ak.continuous).inner i.ax.continuous)
  have co : Continuous (fun q =>
      i.area q * h q * ⟪Y (i.toTestFace.map q),i.Y (i.toTestFace.map q)⟫) :=
    (ca.mul ch).mul ((cy.comp i.ak.continuous).inner i.ay.continuous)
  have cj : Continuous (fun q => i.area q * i.jump q * (h q * g q)) :=
    (ca.mul i.jump_cont).mul (ch.mul cg)
  erw [weightedRow,shapeWork,shapeWork,normalWork,cell_eq co,cell_eq ci,cell_eq cj,
    ← integral_sub (cell_integrable co) (cell_integrable ci),
    ← integral_sub ((cell_integrable co).sub (cell_integrable ci)) (cell_integrable cj)]
  apply integral_congr_ae
  filter_upwards with q
  simp only [shapeRow, Pi.sub_apply]
  ring

/-- A pointwise formula for each of the two pressure rows suffices for the symmetry
hypothesis of the Fredholm reduction. No linear choice of harmonic solutions is required. -/
theorem weighted_symm {X Y : Type*} {i o : CurvedFace}
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (B : X → Y → ℝ) (L : X → Y)
    (h k : X → AnglePoint → ℝ) (r s : Y → AnglePoint → ℝ)
    (ch : ∀ x, Continuous (h x)) (ck : ∀ x, Continuous (k x))
    (scale : ℝ)
    (area : ∀ x y, B x y = scale * (weightedRow i (h x) (r y) + weightedRow o (k x) (s y)))
    (deriv : ∀ g, ∃ a : ShapeDerivative i o (h g) (k g),
      r (L g) = shapeRow i (h g) a.innerSide.Y a.shell.Y ∧
      s (L g) = shapeRow o (k g) a.shell.Y a.outside.Y) :
    ∀ x g, B x (L g) = B g (L x) := by
  intro x g
  obtain ⟨a,ia,oa⟩ := deriv x
  obtain ⟨b,ib,ob⟩ := deriv g
  rw [area,area,ia,oa,ib,ob,
    weighted_shape i (ch x) (ch g) b.innerSide.cy.continuous b.shell.cy.continuous,
    weighted_shape o (ck x) (ck g) b.shell.cy.continuous b.outside.cy.continuous,
    weighted_shape i (ch g) (ch x) a.innerSide.cy.continuous a.shell.cy.continuous,
    weighted_shape o (ck g) (ck x) a.shell.cy.continuous a.outside.cy.continuous]
  exact congrArg (scale * ·) (a.pairing_symm b oi oo axis ci co nest)

end PlasmaLean.Circular.CoilControl.SmoothBoundary
