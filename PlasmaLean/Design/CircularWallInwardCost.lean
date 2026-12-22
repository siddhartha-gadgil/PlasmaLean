/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCompactProbe
public import PlasmaLean.Design.CircularWallCylinderTotal

/-! # Inward tests supported away from another surface -/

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

theorem inward_cost (i : CurvedFace) (out : i.Outward (core i.R i.z))
    {K : Set Space} (ck : IsClosed K) (off : Disjoint K (range i.toTestFace.map)) :
    ∃ h C : ℝ, 0 < h ∧ 0 < C ∧
    ∀ D ⊆ core i.R i.z, MeasurableSet D →
    ∀ F : ℝ → Plane → ℂ, ContDiff ℝ 2 (Function.uncurry F) →
    (∀ r, FacePeriodic (F r)) → ∀ L : ℂ →L[ℝ] ℝ, ‖L‖ ≤ 1 →
    ∃ A : Space → Space, ClosedTest univ A ∧ (∀ x ∈ K, A x = 0) ∧
      (∀ q w, inner ℝ (fderiv ℝ i.toTestFace.map q w) (A (i.toTestFace.map q)) =
        L (fderiv ℝ (F 0) q w)) ∧
      (∫ x in D, ‖A x‖^2) ≤ C * ∫ r in (0:ℝ)..h, cylinderFirst F r := by
  obtain ⟨a,J,pa,pj,probe⟩ := i.flip.compact_probe
  obtain ⟨b,B,pb,pp,bulk⟩ := i.flip.tube_bulk
  obtain ⟨h,χ,M,ph,hd,pm,cc,bd,one,dis,inc⟩ := i.inward_cutoff out ck off (lt_min pa pb)
  let T := 2*M^2*(J^2+1)
  have pt : 0 < T := by unfold T; positivity
  refine ⟨h,B*(T*(4*(2*π)^2)),ph,by positivity,?_⟩
  intro D sub md F cf per L le
  obtain ⟨A,c,t,z,eq,bound⟩ := probe χ M pm cc bd one F cf per L le
  refine ⟨A,t,fun x hx => z x (disjoint_left.mp dis hx),eq,?_⟩
  have cut : D ∩ tsupport χ ⊆ i.flip.tube '' cutBox h := by
    rw [show i.flip.tube = fun p : BoxPoint => i.tube (-p.1,p.2) from funext fun p => i.flip_tube p.1 p.2]
    exact (inter_subset_inter sub Subset.rfl).trans inc
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero md
    (show D ∩ tsupport χ ⊆ D from inter_subset_left) (fun x hx => by
      simp [z x (fun e => hx.2 ⟨hx.1,e⟩)])]
  apply (bulk h ph (lt_min_iff.mp hd).2 _ cut (fun x => ‖A x‖^2)
    (c.norm.pow 2) (fun _ => sq_nonneg _)).trans
  rw [mul_assoc B,mul_assoc T]
  apply mul_le_mul_of_nonneg_left _ pp.le
  have c1 : ContDiff ℝ 1 (Function.uncurry F) := cf.of_le (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left (cylinder_total c1 ph) pt.le)
  rw [← integral_const_mul]
  have cp := compact_cutBox h
  have ca := c.comp (i.flip.tube_analytic i.flip.normal_analytic).continuous
  have cg := ((c1.continuous_fderiv one_ne_zero).norm.pow 2).add (cf.continuous.norm.pow 2)
  apply setIntegral_mono_on (ca.norm.pow 2 |>.continuousOn.integrableOn_compact cp)
    ((continuous_const.mul cg).continuousOn.integrableOn_compact cp) cp.measurableSet
  intro p hp
  exact bound p (by rw [abs_of_nonneg hp.1.1]; exact hp.1.2.trans_lt (lt_min_iff.mp hd).1) hp.2

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
