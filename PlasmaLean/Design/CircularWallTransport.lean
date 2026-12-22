/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTangent
public import PlasmaLean.Design.CircularWallJoint
public import PlasmaLean.Design.CircularWallWeakTransport

/-! # Transport of a vacuum pairing by the frozen field law -/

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

variable {Ω S K : Set Space} {D Y W B : Space → Space} {J : Space → ℝ}

def Frozen (S : Set Space) (D W B : Space → Space) (J : Space → ℝ) :=
  ∀ᵐ x ∂volume.restrict S, J x • B x = W x + fderiv ℝ D x (W x)

theorem transported_pair (cp : IsCompact K) (sub : S ⊆ K) (vac : VacuumField Ω Y)
    (cd : ∀ x ∈ K, ContDiffAt ℝ 1 D x)
    (mem : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ K, slide D t x ∈ Ω)
    (cw : ContinuousOn W K) (no : NoThrough S K W) (law : Frozen S D W B J) :
    (∫ x in S, J x * inner ℝ (B x) (Y (slide D 1 x))) =
      ∫ x in S, inner ℝ (Y x) (W x) := by
  let F := fun t x => inner ℝ (Y (slide D t x)) (W x + t • fderiv ℝ D x (W x))
  let G := fun t x => fderiv ℝ (potential Y D t) x (W x)
  have supp : ∀ᵐ x ∂volume.restrict S, x ∈ K := ae_restrict_of_forall_mem
    cp.measurableSet (fun _ h => h) |>.filter_mono (ae_mono (Measure.restrict_mono sub le_rfl))
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono sub).trans_lt cp.measure_lt_top⟩
  have start : F 0 = fun x => inner ℝ (Y x) (W x) := by ext; simp [F,slide]
  have cy : ContinuousOn Y K := vac.contDiffOn.continuousOn.mono (by
    intro x hx
    simpa [slide] using mem 0 (left_mem_Icc.mpr zero_le_one) x hx)
  have i : IntegrableOn (F 0) S := by
    rw [start]
    exact ((cy.inner (𝕜 := ℝ) cw).integrableOn_compact cp).mono_set sub
  have z (t) (ht : t ∈ Icc (0:ℝ) 1) : (∫ x in S, G t x) = 0 :=
    no _ (fun x hx => potential_reg vac (cd x hx) (mem t ht x hx))
  obtain ⟨_,eq⟩ := weak_transport (F := F) (G := G) cp supp (potential_cont vac cd mem cw)
    (fun x hx t ht => slide_deriv vac ((cd x hx).differentiableAt one_ne_zero)
      (mem t ht x hx) (W x)) z i
  rw [start] at eq
  refine (integral_congr_ae ?_).trans eq
  filter_upwards [law] with x h
  simp only [F,one_smul,← h,real_inner_smul_right,real_inner_comm (Y _)]

end Persist

end PlasmaLean.Circular.Construction.Flow
