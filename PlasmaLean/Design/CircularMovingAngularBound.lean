/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingAngularTest
public import PlasmaLean.Design.CircularMovingFrameInverse
public import PlasmaLean.Design.CircularMovingFluxEnergy

/-! # Dual angular estimates from the flux tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Real Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum
open scoped RealInnerProductSpace



open Newton



def remainderCost (i : CurvedFace) (r s w : Label) :=
  weightedRow i (w*frameRemainder i r s) (w*frameRemainder i r s)

theorem ShapeTrace.angular_bound {i : CurvedFace} {h r s w : Label} {X Y : Space → Space}
    (tx : ShapeTrace i i.X h X) (ty : ShapeTrace i i.Y h Y)
    (cx : Continuous X) (cy : Continuous Y)
    (ch : ContDiff ℝ 1 h) (cr : ContDiff ℝ 1 r) (cs : ContDiff ℝ 1 s) (cw : Continuous w)
    (d : AnglePoint) (frame : ∀ q, i.area q • (r q • i.U q + s q • i.V q) = d)
    {U V E : ℝ} (hx : cell (w*r*flux i X)^2 ≤ U*E)
    (hy : cell (w*s*flux i Y)^2 ≤ V*E) (mass : weightedRow i h h ≤ E) :
    angularTest h w d ^ 2 ≤ 3 * (U + V + remainderCost i r s w) * E := by
  have hz := (weightedRow_cauchy i ch.continuous
    (cw.mul (frameRemainder_cont i cr cs))).trans
    (mul_le_mul_of_nonneg_right mass (weightedRow_nonneg i _))
  rw [tx.test ty cx cy ch cr cs cw d frame]
  unfold remainderCost
  generalize cell (w*r*flux i X) = x at *
  generalize cell (w*s*flux i Y) = y at *
  generalize weightedRow i h (w*frameRemainder i r s) = z at *
  nlinarith only [hx,hy,hz,sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (x-z)]

variable {i o : CurvedFace} {h k : Label}

theorem ShapeDerivative.parts_le (a : ShapeDerivative i o h k) :
    let E := totalEnergy a a
    (∫ x in core i.R i.z, ‖a.innerSide.Y x‖^2) ≤ E ∧
    (∫ x in core o.R o.z \ core i.R i.z, ‖a.shell.Y x‖^2) ≤ E ∧
    (∫ x in (core o.R o.z)ᶜ, ‖a.outside.Y x‖^2) ≤ E ∧
    weightedRow i h h ≤ E ∧ weightedRow o k k ≤ E := by
  have p (S : Set Space) (Y : Space → Space) : 0 ≤ ∫ x in S, ‖Y x‖^2 :=
    integral_nonneg fun _ => sq_nonneg _
  have u := p (core i.R i.z) a.innerSide.Y
  have v := p (core o.R o.z \ core i.R i.z) a.shell.Y
  have w := p (core o.R o.z)ᶜ a.outside.Y
  have r := weightedRow_nonneg i h
  have s := weightedRow_nonneg o k
  simp only [totalEnergy,magnetic,real_inner_self_eq_norm_sq]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

variable (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (a : ShapeDerivative i o h k) {r s w : Label} {u v : Space → ℝ}

include oi oo axis ci co nest a

theorem inner_angular_energy
    (ch : ContDiff ℝ 1 h) (cr : ContDiff ℝ 1 r) (cs : ContDiff ℝ 1 s) (cw : Continuous w)
    (d : AnglePoint) (frame : ∀ q, i.area q • (r q • i.U q + s q • i.V q) = d)
    (cu : ContDiff ℝ 1 u) (cv : ContDiff ℝ 1 v)
    (eu : u ∘ i.toTestFace.map = w*r) (ev : v ∘ i.toTestFace.map = w*s)
    (zero : ∀ q, v (o.toTestFace.map q) = 0) :
    angularTest h w d ^ 2 ≤ 3 * ((∫ x in core i.R i.z, ‖gradient u x‖^2) +
      (∫ x in core o.R o.z \ core i.R i.z, ‖gradient v x‖^2) +
        remainderCost i r s w) * totalEnergy a a := by
  have hx := core_flux_energy i oi axis ci a.innerSide cu
  have hy := shell_inner_flux_energy i o oi oo axis ci co nest a.shell cv zero
  rw [eu] at hx
  rw [ev] at hy
  exact a.innerTrace.angular_bound a.first a.innerSide.cy.continuous
    a.shell.cy.continuous ch cr cs cw d frame
    (hx.trans (mul_le_mul_of_nonneg_left a.parts_le.1 (integral_nonneg fun _ => sq_nonneg _)))
    (hy.trans (mul_le_mul_of_nonneg_left a.parts_le.2.1 (integral_nonneg fun _ => sq_nonneg _)))
    a.parts_le.2.2.2.1

theorem outer_angular_energy
    (ch : ContDiff ℝ 1 k) (cr : ContDiff ℝ 1 r) (cs : ContDiff ℝ 1 s) (cw : Continuous w)
    (d : AnglePoint) (frame : ∀ q, o.area q • (r q • o.U q + s q • o.V q) = d)
    (cu : ContDiff ℝ 1 u) (cv : ContDiff ℝ 1 v) (kv : HasCompactSupport v)
    (eu : u ∘ o.toTestFace.map = w*r) (ev : v ∘ o.toTestFace.map = w*s)
    (zero : ∀ q, u (i.toTestFace.map q) = 0) :
    angularTest k w d ^ 2 ≤ 3 * ((∫ x in core o.R o.z \ core i.R i.z, ‖gradient u x‖^2) +
      (∫ x in (core o.R o.z)ᶜ, ‖gradient v x‖^2) +
        remainderCost o r s w) * totalEnergy a a := by
  have hx := shell_outer_flux_energy i o oi oo axis ci co nest a.shell cu zero
  have hy := exterior_flux_energy o oo (nest (subset_closure axis)) co a.outside a.finite cv kv
  rw [eu] at hx
  rw [ev] at hy
  exact a.second.angular_bound a.outerTrace a.shell.cy.continuous
    a.outside.cy.continuous ch cr cs cw d frame
    (hx.trans (mul_le_mul_of_nonneg_left a.parts_le.2.1 (integral_nonneg fun _ => sq_nonneg _)))
    (hy.trans (mul_le_mul_of_nonneg_left a.parts_le.2.2.1 (integral_nonneg fun _ => sq_nonneg _)))
    a.parts_le.2.2.2.2

end PlasmaLean.Circular.CoilControl.SmoothBoundary
