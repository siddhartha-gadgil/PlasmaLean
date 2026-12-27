/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBulkDilation

/-! # Weak exterior flux under spatial dilation -/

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
open AmbientShift
open scoped ContDiff

open Metric


open Frequency



open Stress Fields.CylAlgebra

open TraceProduct



open Fields.QSRank


namespace Dilation
variable {L : ℝ}

/-- Finite energy and the signed exterior flux identity, stated on one face. -/
def Exterior (D : Set Space) (T : Map3) (B : Space → Space) (k : Label)
    (Z : Space → Space) : Prop :=
  MemLp Z 2 (volume.restrict D) ∧
    ∀ u : Space → ℝ, ContDiff ℝ 2 u → HasCompactSupport u →
      (∫ x in D, ⟪Z x, gradient u x⟫) = -SmoothBoundary.cell (fun r =>
        k r * fderiv ℝ u (T r) (faceJac T r • B (T r)))

theorem memLp_back (pl : 0 < L) {D : Set Space} (md : MeasurableSet D)
    {Z : Space → Space} (m : MemLp Z 2 (volume.restrict D)) :
    MemLp (Z ∘ back L) 2 (volume.restrict (back L ⁻¹' D)) := by
  have mb : Measurable (back L) := by unfold back; fun_prop
  apply MemLp.comp_of_map _ mb.aemeasurable
  rw [← Measure.restrict_map mb md]
  unfold back
  rw [Measure.map_addHaar_smul volume (inv_ne_zero pl.ne'),Measure.restrict_smul]
  exact m.smul_measure ENNReal.ofReal_ne_top

theorem Exterior.dilate {D : Set Space} {T : Map3} {B Z : Space → Space} {k : Label}
    (e : Exterior D T B k Z) (pl : 0 < L) (md : MeasurableSet D) :
    Exterior (back L ⁻¹' D) (L • T) (B ∘ back L) k (L⁻¹ • (Z ∘ back L)) := by
  refine ⟨(memLp_back pl md e.1).const_smul _,?_⟩
  intro u cu ku
  let g := fun x : Space => u (L • x)
  have cg : ContDiff ℝ 2 g :=
    cu.comp (by fun_prop : ContDiff ℝ 2 (fun x : Space => L • x))
  have kg : HasCompactSupport g := by
    have p := ku.comp_homeomorph (Homeomorph.smulOfNeZero L pl.ne' : Space ≃ₜ Space)
    exact p
  have b (x : Space) : L • back L x = x := smul_inv_smul₀ pl.ne' _
  have s (x : Space) : back L (L • x) = x := inv_smul_smul₀ pl.ne' _
  have bulk (x) :
      ⟪(L⁻¹ • (Z ∘ back L)) x,gradient u x⟫ =
        (L^2)⁻¹ * ⟪Z (back L x), gradient g (back L x)⟫ := by
    rw [real_inner_comm,inner_gradient_left,real_inner_comm,inner_gradient_left]
    unfold g
    rw [fderiv_comp_smul,b]
    change fderiv ℝ u x (L⁻¹ • Z (back L x)) =
      (L^2)⁻¹ * (L • fderiv ℝ u x (Z (back L x)))
    rw [map_smul,smul_eq_mul,smul_eq_mul]
    field_simp
  have surf (q) :
      k q * fderiv ℝ u ((L • T) q) (faceJac (L • T) q • (B ∘ back L) ((L • T) q)) =
        L * (k q * fderiv ℝ g (T q) (faceJac T q • B (T q))) := by
    unfold g
    rw [fderiv_comp_smul,faceJac_dilate]
    simp only [Pi.smul_apply,Function.comp_apply,s,smul_eq_mul]
    change k q * fderiv ℝ u (L • T q) ((L^2 * faceJac T q) • B (T q)) =
      L * (k q * (L • fderiv ℝ u (L • T q) (faceJac T q • B (T q))))
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    ring
  simp_rw [bulk,surf]
  rw [integral_const_mul,pull_volume pl md (fun x => ⟪Z x,gradient g x⟫),e.2 g cg kg]
  simp only [SmoothBoundary.cell,intervalIntegral.integral_const_mul]
  field_simp

end Dilation

variable {K : Set Space} {n : ℕ} {j : Jet K n} {A B D E : Map3} {l L : ℝ}
  {v : TraceVacuum l j A B D E} {H Z : Space → Space} {k : Label}

theorem ExteriorTest.dilate (e : ExteriorTest v H k Z) (pl : 0 < L) :
    Dilation.Exterior (Dilation.back L ⁻¹' (core v.S v.w)ᶜ) (L • Forms.torusMap v.S v.w)
      ((H+v.correction.Y) ∘ Dilation.back L) k (L⁻¹ • (Z ∘ Dilation.back L)) :=
  Dilation.Exterior.dilate e pl v.dom.oo.measurableSet.compl

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
