/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphIncidentLoad
public import PlasmaLean.Design.CircularMovingOrbitSolve

/-! # Continuous linear dependence of exterior Neumann data -/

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

open Fields.QSRank CoilControl.Newtonian Newtonian.Smooth

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

private theorem integrated_observation (f : G → Plane → ℝ)
    (cf : ∀ g, Continuous (f g)) (obs : ∀ q, ∃ L : G →L[ℝ] ℝ, ∀ g, L g = f g q) :
    ∃ R : G →L[ℝ] ℝ, ∀ g, R g = ∫ q, f g q ∂cellMeasure := by
  let : CompactSpace ↥angularCell :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  choose L e using obs
  obtain ⟨T,hT⟩ := Presented.observation (fun q : ↥angularCell => L q)
    (fun q : ↥angularCell => ContinuousMap.evalCLM ℝ (M := ℝ) q)
    (fun _ _ h => ContinuousMap.ext h)
    (fun g => ⟨⟨_,(cf g).comp continuous_subtypeVal⟩,fun q => (e q g).symm⟩)
  have int (u : C(↥angularCell, ℝ)) : Integrable u squareMeasure :=
    u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let A : C(↥angularCell, ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun u => ∫ q, u q ∂squareMeasure
    map_add' := fun u v => integral_add (int u) (int v)
    map_smul' := fun a u => integral_smul a u }
  have bd (u : C(↥angularCell, ℝ)) : ‖A u‖ ≤ squareMeasure.real univ * ‖u‖ := by
    change ‖∫ q, u q ∂squareMeasure‖ ≤ _
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (.of_forall fun x => u.norm_coe_le_norm x)
  refine ⟨(A.mkContinuous _ bd).comp T,fun g => ?_⟩
  have he (q : ↥angularCell) : T g q = f g q := (hT g q).trans (e q g)
  change (∫ q, T g q ∂squareMeasure) = _
  simp_rw [he]
  refine (integral_subtype (s := angularCell)
    (measurableSet_Icc.prod measurableSet_Icc) (f g)).trans ?_
  rw [cellMeasure,Measure.restrict_congr_set Ioc_ae_eq_Icc,Measure.prod_restrict,
    Measure.volume_eq_prod ℝ ℝ]
  rfl

/-- Pointwise bounded linear dependence of incident boundary fields induces a
bounded linear family of finite-energy Neumann corrections. -/
theorem incident_neumann_operator (o : CurvedFace) (oo : o.Outward (core o.R o.z))
    (co : IsCompact (closure (core o.R o.z))) {K : Set Space}
    (inside : closure (core o.R o.z) ⊆ interior K) (I : G → Space → Space)
    (vac : ∀ g, VacuumField (interior K) (I g))
    (obs : ∀ q, ∃ L : G →L[ℝ] Space, ∀ g, L g = I g (o.toTestFace.map q)) :
    ∃ T : G →L[ℝ] gradientSpace (core o.R o.z)ᶜ, ∀ g,
      ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        (∫ x in (core o.R o.z)ᶜ, ⟪(T g).val x,gradient φ x⟫) =
          -(∫ q, SmoothBoundary.flux o (I g) q * φ (o.toTestFace.map q) ∂cellMeasure) := by
  have ro : range o.toTestFace.map ⊆ closure (core o.R o.z) := by
    rw [o.closure_core_eq oo]
    exact subset_union_right
  have load (u : potentials) : ∃ R : G →L[ℝ] ℝ, ∀ g, R g =
      ∫ q, SmoothBoundary.flux o (I g) q * u.val (o.toTestFace.map q) ∂cellMeasure := by
    apply integrated_observation
    · intro g
      have c : Continuous (I g ∘ o.toTestFace.map) :=
        (vac g).contDiffOn.continuousOn.comp_continuous o.ak.continuous
          (fun q => inside (ro (mem_range_self q)))
      exact ((o.area_smooth (n := 2)).continuous.mul (c.inner o.normal_analytic.continuous)).mul
        ((test_regularity u).1.continuous.comp o.ak.continuous)
    · intro q
      obtain ⟨L,h⟩ := obs q
      refine ⟨(o.area q * u.val (o.toTestFace.map q)) • ((innerSL ℝ (o.N q)).comp L),fun g => ?_⟩
      change o.area q * u.val (o.toTestFace.map q) * ⟪o.N q,L g⟫ = _
      rw [h,real_inner_comm]
      unfold SmoothBoundary.flux
      ring
  choose L hL using load
  let D := (core o.R o.z)ᶜ
  let R := fun u : potentials => innerSL ℝ (testMap D u)
  have sep (x y : gradientSpace D) (h : ∀ u, R u x = R u y) : x = y := by
    have e : (fun z => ⟪z,x⟫) = (fun z => ⟪z,y⟫) :=
      (testMap_dense D).equalizer (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const) (funext h)
    exact ext_inner_left ℝ (congrFun e)
  have rep (u : potentials) (x : gradientSpace D) :
      R u x = ∫ z in D, ⟪x.val z,gradient u.val z⟫ := by
    change ⟪testMap D u,x⟫ = _
    rw [real_inner_comm]
    exact shell_inner x.val (test_gradient_mem D (test_regularity u).1 (test_regularity u).2)
  have get (g : G) : ∃ y, ∀ u, R u y = (-L u) g := by
    obtain ⟨y,hy,_⟩ := incident_neumann o oo co inside (vac g)
    refine ⟨y,fun u => ?_⟩
    rw [rep,show ∀ u g, (-L u) g = -(L u g) from fun _ _ => rfl,hL]
    exact hy _ (test_regularity u).1 (test_regularity u).2
  obtain ⟨T,hT⟩ := Presented.observation (fun u => -L u) R sep get
  refine ⟨T,fun g φ c k => ?_⟩
  have e := hT g ⟨φ,c,k⟩
  rw [rep,show ∀ u g, (-L u) g = -(L u g) from fun _ _ => rfl,hL] at e
  exact e

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
