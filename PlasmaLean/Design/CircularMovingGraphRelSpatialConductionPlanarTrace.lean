/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarOrientation

/-! # One-sided vacuum periods on regular moved faces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Vacuum Forms Stress CoilControl CoilControl.SmoothBoundary
open PhaseData CurvedFace Fields.QSRank Design.RationalStellarator
variable {Ψ : Space ≃ₜ Space} {i : CurvedFace} {R z : ℝ → ℝ → ℝ}
    {B F : Space → Space} {U D : Set Space} {σ : ℝ}

/-- Taking the one-sided closure only needs continuity of curl at the
point of the trace. -/
theorem trace_curl (b : SideVacuum U D B) {p : Space}
    (hp : p ∈ closure D) (hu : p ∈ U) : fieldCurl B p = 0 := by
  have c : ContinuousAt (fderiv ℝ B) p :=
    (b.contDiffOn.contDiffAt (b.isOpen.mem_nhds hu)).continuousAt_fderiv one_ne_zero
  have k : ContinuousAt (fieldCurl B) p := by
    unfold fieldCurl curlOp
    fun_prop
  by_contra h
  obtain ⟨x,m,d⟩ := mem_closure_iff_nhds.mp hp _ (k.eventually_ne h)
  exact m (b.curl_eq_zero x d)

/-- The equation is used only at the trace, allowing a non-vacuum C¹
extension through the interface. -/
theorem trace_period (e : EmbeddedTorus R z) (b : SideVacuum U D B)
    (inc : closure D ⊆ U) (mem : ∀ q, torusMap R z q ∈ closure D)
    (φ ψ : ℝ) : poloidalPeriod B R z φ = poloidalPeriod B R z ψ := by
  have m (q) := inc (mem q)
  have t := e.toPeriodicC2Torus
  have sym (p x y) :
      fderiv ℝ (torusForm B R z) p x y = fderiv ℝ (torusForm B R z) p y x := by
    have h : IsSymmSndFDerivAt ℝ (torusMap R z) p :=
      t.contDiff_torusMap.contDiffAt.isSymmSndFDerivAt
        (by rw [minSmoothness_of_isRCLikeNormedField])
    rw [t.fderiv_torusForm_apply b.isOpen b.contDiffOn m,
      t.fderiv_torusForm_apply b.isOpen b.contDiffOn m,h.eq x y,
      inner_apply_symm_of_curlOp_eq_zero (trace_curl b (mem p) (m p))]
  obtain ⟨χ,d⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_univ
    (t.differentiable_torusForm b.isOpen b.contDiffOn m).differentiableOn (fun p _ => sym p)
  exact t.poloidalPeriod_eq_of_potential
    (continuousAt_of_contDiffOn_torus b.isOpen b.contDiffOn m) (fun p => d p (mem_univ p)) φ ψ

/-- A global Gauss test with the correct trace on the closed side. -/
theorem longitude_test (b : SideVacuum U D B) (cp : IsCompact (closure D))
    (inc : closure D ⊆ U) (off : closure D ⊆ domain) :
    ∃ F : Space → Space, ContDiff ℝ 1 F ∧
      (∀ p ∈ closure D, fieldDiv F p = 0) ∧
      (∀ p ∈ closure D, F p = cross (B p) (longitudeField p)) := by
  obtain ⟨V,op,sub,c,h⟩ := longitude_closed
  let W := fun x => crossBilinear (B x) (longitudeField x)
  have reg : ContDiffOn ℝ 1 W (U ∩ V) :=
    (crossBilinear.contDiff.comp_contDiffOn
      (b.contDiffOn.mono inter_subset_left)).clm_apply (c.mono inter_subset_right)
  obtain ⟨F,cf,_,eq⟩ := CurvedFace.cut_regular cp (b.isOpen.inter op)
    (subset_inter inc (off.trans sub)) (by norm_num) reg
  refine ⟨F,cf,?_,fun p hp => (eq p hp).eq_of_nhds⟩
  intro p hp
  rw [fieldDiv,(eq p hp).fderiv_eq]
  exact cross_div_zero
    ((b.contDiffOn.contDiffAt (b.isOpen.mem_nhds (inc hp))).differentiableAt one_ne_zero)
    ((c.contDiffAt (op.mem_nhds (sub (off hp)))).differentiableAt one_ne_zero)
    (trace_curl b hp (inc hp)) (h p (sub (off hp)))

private theorem gram (b a v w : Space) :
    ⟪cross b a,cross v w⟫ = ⟪b,v⟫ * ⟪a,w⟫ - ⟪b,w⟫ * ⟪a,v⟫ := by
  simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

/-- The flux of the longitude test is the signed meridional period
times one turn. The sign comes from the actual moving normal. -/
theorem longitude_flux (e : EmbeddedTorus R z) (b : SideVacuum U D B)
    (inc : closure D ⊆ U) (mem : ∀ q, torusMap R z q ∈ closure D)
    (reg : RegularMove Ψ) (m : movedPoint Ψ i = torusMap R z)
    (o : Oriented Ψ i (torusMap R z) σ)
    (eq : ∀ p ∈ closure D, F p = cross (B p) (longitudeField p)) (φ : ℝ) :
    movedFlux Ψ i F = 2*π * (σ * Stress.meridional (torusMap R z) B φ) := by
  let f := fun q => torusForm B R z q (1,0)
  have cf : Continuous f :=
    (e.toPeriodicC2Torus.continuous_torusForm (B := B)
      (continuousAt_of_contDiffOn_torus b.isOpen b.contDiffOn (fun q => inc (mem q)))).clm_apply
      continuous_const
  have trace : SmoothBoundary.flux i (fluxPull Ψ F) = fun q => σ * f q := by
    funext q
    let J := fderiv ℝ (torusMap R z) q
    let p := torusMap R z q
    have pull (v) : ⟪longitudeField p,J v⟫ = v.2 := DFunLike.congr_fun (longitude e q) v
    have val : ⟪F p,cross (J (1,0)) (J (0,1))⟫ = f q := by
      rw [eq p (mem q),gram,pull,pull,mul_one,mul_zero,sub_zero]
      rfl
    rw [reg.flux_eq i F,m,← val]
    unfold J
    rw [o.2,real_inner_smul_right,← mul_assoc,← mul_assoc,o.sq,one_mul]
  have int := cell_integrable cf
  rw [movedFlux,trace,integral_const_mul,cellMeasure]
  rw [cellMeasure] at int
  rw [integral_prod_symm _ int]
  have fixed (t : ℝ) : (∫ x in Ioc (0:ℝ) (2*π), f (x,t)) = poloidalPeriod B R z φ := by
    rw [← intervalIntegral.integral_of_le two_pi_pos.le]
    exact trace_period e b inc mem t φ
  simp only [fixed]
  rw [← intervalIntegral.integral_of_le two_pi_pos.le,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,mul_left_comm]
  rfl

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
