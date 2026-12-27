/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphIncidentRegular
public import PlasmaLean.Design.CircularMovingGraphClassicalFields

/-! # Exterior Green data of arbitrary finite order -/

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
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth


variable {U : Set Space} {work : (Space → Space) → ℝ} {φ : Space → ℝ}

private theorem along_test (e : Space) (c : ContDiff ℝ 3 φ) (k : HasCompactSupport φ) :
    ContDiff ℝ 2 (derivAlong e φ) ∧ HasCompactSupport (derivAlong e φ) ∧
    ContDiff ℝ 2 (rotAlong e φ) ∧ HasCompactSupport (rotAlong e φ) := by
  have dg : ContDiff ℝ 2 (gradient φ) :=
    (InnerProductSpace.toDual ℝ Space).symm.contDiff.comp (c.fderiv_right (by norm_num))
  refine ⟨dg.inner ℝ contDiff_const,k.of_isClosed_subset (isClosed_tsupport _) ?_,
    (crossBilinear e).contDiff.comp dg,k.of_isClosed_subset (isClosed_tsupport _) ?_⟩
  · exact grad_test_support fun _ h => by simp [derivAlong,h]
  · exact grad_test_support fun x h => by
      change crossBilinear e (gradient φ x) = _
      rw [h,map_zero]


variable {K : Set Space} {I : Space → Space}

/-- The exterior tangential current can be represented at any finite order. -/
theorem incident_current (m : ℕ) (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K) (vac : VacuumField (interior K) I)
    {w : gradientSpace (core o.R o.z)ᶜ}
    (hw : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        (∫ x in (core o.R o.z)ᶜ, ⟪w.val x,gradient φ x⟫) =
          -(∫ q, SmoothBoundary.flux o I q * φ (o.toTestFace.map q) ∂cellMeasure)) :
    ∃ J : BoundaryCurrent m o, J.Represents w := by
  obtain ⟨_,reg⟩ := incident_regular (m+5) (by omega) o oo co inside vac hw
  have axis : circle 0 ∈ core o.R o.z := by
    obtain ⟨δ,pδ,r⟩ := oo
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(r _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)
  have sep : Disjoint (range i.toTestFace.map) (range o.toTestFace.map) := by
    apply disjoint_left.mpr
    intro p hp
    have a : p ∈ closure (core i.R i.z) := by
      rw [i.closure_core_eq oi]
      exact .inr hp
    exact pathComponentIn_subset (nest a)
  obtain ⟨P,_,r⟩ := i.shift_pair o sep (1,0) (1,0)
  obtain ⟨Q,_,t⟩ := i.shift_pair o sep (0,1) (0,1)
  exact reg.current (s := m+4) le_rfl le_rfl (weak_cross_exterior o i oo axis co) sep
    (ShapeDerivative.core_measurable o).compl r.exterior_image t.exterior_image r t

private theorem incident_split {o : CurvedFace} {m : ℕ}
    (oo : o.Outward (core o.R o.z)) (axis : circle 0 ∈ core o.R o.z)
    (co : IsCompact (closure (core o.R o.z))) (cf : Continuous (SmoothBoundary.flux o I))
    {v : gradientSpace (core o.R o.z)ᶜ}
    (weak : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        (∫ x in (core o.R o.z)ᶜ, ⟪v.val x,gradient φ x⟫) =
          -(∫ q, SmoothBoundary.flux o I q * φ (o.toTestFace.map q) ∂cellMeasure))
    {J : BoundaryCurrent m o} (cur : J.Represents v) (e : Space)
    (c : ContDiff ℝ 3 φ) (k : HasCompactSupport φ) :
    (∫ x in (core o.R o.z)ᶜ, ⟪e,v.val x⟫ * fieldDiv (gradient φ) x) =
      surfaceLoad o (fun q => (-SmoothBoundary.flux o I q) • e + cross (J.J q) e) φ := by
  let U := (core o.R o.z)ᶜ
  obtain ⟨cp,kp,cz,kz⟩ := along_test e c k
  let ψ := derivAlong e φ
  let Z := rotAlong e φ
  have gi : IntegrableOn (fun x => ⟪gradient ψ x,v.val x⟫) U := by
    have m := test_gradient_mem U cp kp
    apply (L2.integrable_inner (𝕜 := ℝ) (m.toLp _) v.val).congr
    filter_upwards [m.coeFn_toLp] with x hx
    rw [hx]
  have cc : Continuous (fieldCurl Z) := by
    have da := cz.continuous_fderiv (by norm_num)
    unfold fieldCurl curlOp Z
    fun_prop
  have kc : HasCompactSupport (fieldCurl Z) := by
    refine (kz.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    simp [fieldCurl,Z,hx,curlOp]
  have a : (fun x => ⟪e,v.val x⟫ * fieldDiv (gradient φ) x) =
      fun x => ⟪gradient ψ x,v.val x⟫ + ⟪fieldCurl Z x,v.val x⟫ := by
    funext x
    rw [mul_comm,← real_inner_smul_left,laplace_split c,inner_add_left]
    rfl
  have b : (fun x => ⟪gradient ψ x,v.val x⟫) = fun x => ⟪v.val x,gradient ψ x⟫ :=
    funext fun x => real_inner_comm _ _

  have ml := cell_integrable (cf.mul (cp.continuous.comp o.ak.continuous))
  have mr : Integrable (fun q => ⟪Z (o.toTestFace.map q),J.J q⟫) cellMeasure :=
    cell_integrable ((cz.continuous.comp o.ak.continuous).inner J.smooth.continuous)
  erw [a,integral_add gi (integrable_pair cc kc v),b,weak ψ cp kp,
    cur.exterior_two oo axis co cz kz,BoundaryCurrent.pair,← integral_neg,← integral_add ml.neg mr]
  unfold surfaceLoad
  apply integral_congr_ae
  filter_upwards with q
  have cyc (u w : Space) : ⟪cross e u,w⟫ = ⟪u,cross w e⟫ := by
    simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
    ring
  simp only [Pi.neg_apply,Pi.mul_apply,Function.comp_apply,Z,derivAlong,rotAlong,cyc,inner_add_right,real_inner_smul_right,neg_mul]
  rfl

/-- Each scalar component of the weak correction determines smooth Dirichlet
and Neumann data. Any extension with these traces realizes the Green identity. -/
theorem incident_green_data (n : ℕ) (hn : 2 ≤ n) (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K) (vac : VacuumField (interior K) I)
    {w : gradientSpace (core o.R o.z)ᶜ}
    (hw : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        (∫ x in (core o.R o.z)ᶜ, ⟪w.val x,gradient φ x⟫) =
          -(∫ q, SmoothBoundary.flux o I q * φ (o.toTestFace.map q) ∂cellMeasure)) (e : Space) :
    ∃ a b : Plane → ℝ, ContDiff ℝ n a ∧ ContDiff ℝ n b ∧
      (∀ p q, o.toTestFace.map p = o.toTestFace.map q → a p = a q) ∧
      (∀ p q, o.toTestFace.map p = o.toTestFace.map q → b p = b q) ∧
      ∀ u : Space → ℝ, ContDiff ℝ 3 u → HasCompactSupport u →
        (∀ q, u (o.toTestFace.map q) = a q) →
        (∀ q, ⟪gradient u (o.toTestFace.map q),o.N q⟫ = b q) →
        ∀ φ : Space → ℝ, ContDiff ℝ 3 φ → HasCompactSupport φ →
          (∫ x in (core o.R o.z)ᶜ, ⟪e,w.val x⟫ * fieldDiv (gradient φ) x) =
            (∫ x in (core o.R o.z)ᶜ, u x * fieldDiv (gradient φ) x) -
            (∫ x in (core o.R o.z)ᶜ, φ x * fieldDiv (gradient u) x) := by
  obtain ⟨J,cur⟩ := incident_current (n+1) i o oi oo co nest inside vac hw
  have axis : circle 0 ∈ core o.R o.z := by
    obtain ⟨δ,pδ,r⟩ := oo
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(r _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)
  have ro : range o.toTestFace.map ⊆ closure (core o.R o.z) := by
    rw [o.closure_core_eq oo]
    exact subset_union_right
  have cf : ContDiff ℝ (↑(n+1 : ℕ)) (SmoothBoundary.flux o I) := by
    have di : ContDiff ℝ (↑(n+1 : ℕ)) (I ∘ o.toTestFace.map) :=
      contDiff_iff_contDiffAt.mpr fun q =>
        (vac.analyticOnNhd _ (inside (ro (mem_range_self q)))).contDiffAt.comp q
          o.ak.contDiff.contDiffAt
    exact o.area_smooth.mul (di.inner ℝ o.normal_analytic.contDiff)
  let W := fun q => (-SmoothBoundary.flux o I q) • e + cross (J.J q) e
  let T := fun q => (o.area q)⁻¹ • W q
  have ct : ContDiff ℝ (↑(n+1 : ℕ)) T := o.inv_area_smooth.smul
    ((cf.neg.smul contDiff_const).add ((crossBilinear.contDiff.comp J.smooth).clm_apply contDiff_const))
  have desc (p q : Plane) (h : o.toTestFace.map p = o.toTestFace.map q) : T p = T q := by
    have f := flux_periodic o I
    unfold T W
    rw [o.descends o.area_periodic.first o.area_periodic.second p q h,
      J.descends p q h,o.descends f.first f.second p q h]
  have np (p q : Plane) (h : o.toTestFace.map p = o.toTestFace.map q) : o.N p = o.N q := by
    obtain ⟨m,l,rfl⟩ := o.emb.injective p q h
    exact (o.per _ (fun t => periodic_add_int o.emb.periodicTorus.torusMap_add_θ
      o.emb.periodicTorus.torusMap_add_φ t m l) p).symm
  have cr : ContDiff ℝ (↑(n+1 : ℕ)) (fun q => cross (T q) (o.N q)) :=
    (crossBilinear.contDiff.comp ct).clm_apply o.normal_analytic.contDiff
  obtain ⟨R,cR,_,_,r⟩ := o.trace_order cr
    (fun p q h => congrArg₂ cross (desc p q h) (np p q h)) isClosed_empty (empty_disjoint _)
  have dc : ContDiff ℝ n (fieldCurl R) := by
    have u : fieldCurl R = curlCLM ∘ fderiv ℝ R := by
      funext x
      rw [fieldCurl,Forms.curlOp_eq_curl]
      rfl
    rw [u]
    exact curlCLM.contDiff.comp (cR.fderiv_right (by simp))
  have ca : ContDiff ℝ n (fun q => ⟪T q,o.N q⟫) :=
    (ct.of_le (by simp)).inner ℝ o.normal_analytic.contDiff
  have cb : ContDiff ℝ n (fun q => -⟪fieldCurl R (o.toTestFace.map q),o.N q⟫) :=
    ((dc.comp o.ak.contDiff).inner ℝ o.normal_analytic.contDiff).neg
  refine ⟨_,_,ca,cb,fun p q h => by rw [desc p q h,np p q h],
    fun p q h => by rw [np p q h,h],?_⟩
  intro u cu ku a b φ c k
  rw [incident_split oo axis co cf.continuous hw cur e c k,green_exterior o oo axis co cu ku c k]
  exact surface_green o oo axis co (W := W)
    (cR.of_le (by exact_mod_cast (show 2 ≤ n+1 by omega))) (cu.of_le (by norm_num))
    (c.of_le (by norm_num)) r a b

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
