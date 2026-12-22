/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallInwardCost
public import PlasmaLean.Design.CircularWallInnerAction

/-! # The plasma directional estimate away from other interfaces -/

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

open PhaseData
namespace CurvedFace

def InwardLaw (i : CurvedFace) (K D : Set Space) (L : ℝ) (Φ : ℝ → Space ≃ₜ Space) :=
  ∀ A : Space → Space, ClosedTest univ A → (∀ x ∈ K, A x = 0) →
    (∫ x in D, inner ℝ (deriv (fun t => fieldPath Φ (L • i.X) t x) 0) (A x)) =
      -i.innerResponse Φ L A

theorem inward_direction (i : CurvedFace) (out : i.Outward (core i.R i.z))
    {K : Set Space} (ck : IsClosed K) (off : Disjoint K (range i.toTestFace.map)) :
    ∃ h C : ℝ, 0 < h ∧ 0 < C ∧
    ∀ D ⊆ core i.R i.z, MeasurableSet D →
    ∀ L : ℝ, 0 < L → RegionField D (L • i.X) → ∀ Φ : ℝ → Space ≃ₜ Space, SmoothPath Φ →
    i.InwardLaw K D L Φ →
    DensityFlux (i.density (i.normalSpeed Φ)) i.toTestFace.map (i.X ∘ i.toTestFace.map)
      C (normalizeCost L (magneticCost Φ (L • i.X) D)) 0 h := by
  obtain ⟨h,B,ph,pb,get⟩ := i.inward_cost out ck off
  let c := ((2*π)⁻¹)^2
  have pc : 0 < c := by unfold c; positivity
  refine ⟨h,2*c*B,ph,by positivity,?_⟩
  intro D sub md L pl reg Φ m act U du F a per
  have pr := get D sub md F a.contDiff per
  let I := ∫ r in (0:ℝ)..h, cylinderFirst F r
  have scalar (R : ℂ →L[ℝ] ℝ) (le : ‖R‖ ≤ 1) :
      ∃ A, ClosedTest (range i.toTestFace.map) A ∧
        (∀ q, inner ℝ (i.X (i.toTestFace.map q)) (A (i.toTestFace.map q)) =
          R (faceDir U (F 0) q)) ∧ (i.innerResponse Φ L A)^2 ≤ magneticCost Φ (L • i.X) D * (B * I) := by
    obtain ⟨A,t,z,e,b⟩ := pr R le
    refine ⟨A,test_restrict t _,?_,?_⟩
    · intro q
      have eq := e q (U q)
      rw [du] at eq
      exact eq
    · have mf := (test_restrict t (closure D)).mem reg.1
      have bd := test_bound (reg.rate_mem m)
        (mf.mono_measure (Measure.restrict_mono subset_closure le_rfl))
      rw [act A t z,neg_sq] at bd
      exact bd.trans (mul_le_mul_of_nonneg_left b (by positivity))
  obtain ⟨A,ta,ea,xa⟩ := scalar Complex.reCLM (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by simpa using Complex.abs_re_le_norm z))
  obtain ⟨B',tb,eb,xb⟩ := scalar Complex.imCLM (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by simpa using Complex.abs_im_le_norm z))
  have eq := i.inner_action m (G := faceDir U (F 0)) ta tb
    (fun q => by rw [ea,eb]; exact (Complex.re_add_im _).symm) L
  rw [zero_mul,add_zero]
  change ‖i.observe Φ (faceDir U (F 0))‖^2 ≤ 2*c*B * (c * magneticCost Φ (L • i.X) D / L^2 * I)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pl)
  rw [eq]
  apply (mul_le_mul_of_nonneg_left (add_le_add xa xb) (sq_nonneg c)).trans
  exact le_of_eq (by field_simp; ring)

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
