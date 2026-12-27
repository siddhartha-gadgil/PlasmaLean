/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphStackClassical
public import PlasmaLean.Design.CircularMovingWeakDipole
public import PlasmaLean.Design.CircularMovingVectorTrace
public import PlasmaLean.Design.CircularClockPrimitive

/-! # Exterior Neumann data for a general incident vacuum field -/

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

private theorem primitive_period {f : ℝ → ℝ} (cf : Continuous f) (p : Function.Periodic f (2*π))
    (z : (∫ t in (0:ℝ)..2*π, f t) = 0) (x : ℝ) :
    (∫ t in (0:ℝ)..x+2*π, f t) = ∫ t in (0:ℝ)..x, f t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable 0 x)
    (cf.intervalIntegrable _ _),p.intervalIntegral_add_eq _ 0,zero_add,z,add_zero]

private theorem line_parts {f : ℝ → ℝ} (cf : Continuous f)
    (zero : (∫ t in (0:ℝ)..2*π, f t) = 0) {g h : ℝ → ℝ}
    (dg : ∀ t, HasDerivAt g (h t) t) (ch : Continuous h) :
    (∫ t in (0:ℝ)..2*π, f t * g t) =
    ∫ t in (0:ℝ)..2*π, (-(∫ s in (0:ℝ)..t, f s)) * h t := by
  have de (x : ℝ) : HasDerivAt (fun t => ∫ s in (0:ℝ)..t, f s) (f x) x :=
    (cf.integral_hasStrictDerivAt 0 x).hasDerivAt
  simp only [neg_mul, intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun t _ => de t) (fun t _ => dg t)
    (cf.intervalIntegrable _ _) (ch.intervalIntegrable _ _)]
  simp [zero]


private theorem angular_parts {f : Plane → ℝ} (c : ContDiff ℝ 2 f) (p : Periodic f)
    (zero : (∫ q, f q ∂cellMeasure) = 0) :
    ∃ a b : Plane → ℝ, ContDiff ℝ 2 a ∧ ContDiff ℝ 2 b ∧ Periodic a ∧ Periodic b ∧
      ∀ g : Plane → ℝ, ContDiff ℝ 1 g →
        (∫ q, f q * g q ∂cellMeasure) =
        ∫ q, a q * fderiv ℝ g q (1,0) + b q * fderiv ℝ g q (0,1) ∂cellMeasure := by
  have cf := c.continuous
  let m := fun y => (∫ x in (0:ℝ)..2*π, f (x,y)) / (2*π)
  have dm : ContDiff ℝ 2 m := by
    have d : ContDiff ℝ 2 (fun p : ℝ × ℝ => f (p.2,p.1)) := c.comp (by fun_prop)
    have hi := ContDiffOn.parametric_integral (μ := volume) (f := fun y x => f (x,y)) (𝕜 := ℝ)
      (n := 2) isOpen_univ (isCompact_Icc (a := (0:ℝ)) (b := 2*π)) Ioc_subset_Icc_self
      d.contDiffOn measure_Ioc_lt_top.ne
    simp only [m,intervalIntegral.integral_of_le two_pi_pos.le]
    exact (contDiffOn_univ.mp hi).div_const _
  have pm (y : ℝ) : m (y+2*π) = m y := by simp only [m,p.second]
  let u := fun q : Plane => f q - m q.2
  let v := fun q : Plane => m q.2
  have dv : ContDiff ℝ 2 v := dm.comp contDiff_snd
  have du : ContDiff ℝ 2 u := c.sub dv
  have cu := du.continuous
  have cv := dv.continuous
  have split (q : Plane) : f q = u q + v q := (sub_add_cancel _ _).symm
  have zu (y) : (∫ x in (0:ℝ)..2*π, u (x,y)) = 0 := by
    change (∫ x in (0:ℝ)..2*π, f (x,y) - m y) = 0
    erw [intervalIntegral.integral_sub ((cf.comp (continuous_id.prodMk (continuous_const
      (y := y)))).intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_div_cancel₀ _ two_pi_pos.ne', sub_self]
  have zv (_x : ℝ) : (∫ y in (0:ℝ)..2*π, v (_x,y)) = 0 := by
    unfold cellMeasure at zero
    rw [integral_prod_symm _ (cell_integrable cf)] at zero
    simp only [v,m,intervalIntegral.integral_of_le two_pi_pos.le,integral_div,zero,zero_div]
  let a := fun q : Plane => -(∫ t in (0:ℝ)..q.1, u (t,q.2))
  let b := fun q : Plane => -(∫ t in (0:ℝ)..q.2, v (q.1,t))
  have da : ContDiff ℝ 2 a := by
    have d : ContDiff ℝ 2 (fun q : Plane => u (q.2,q.1)) := du.comp (by fun_prop)
    have e := (clock_primitive_order (n := 2) d 0).comp
      (show ContDiff ℝ 2 (fun q : Plane => (q.2,q.1)) by fun_prop)
    simpa only [Nat.cast_ofNat,a,mul_zero,add_zero,Function.comp_def] using e.neg
  have db : ContDiff ℝ 2 b := by
    simpa only [Nat.cast_ofNat,b,mul_zero,add_zero] using (clock_primitive_order (n := 2) dv 0).neg
  have pa : Periodic a := by
    constructor
    · intro x y
      exact congrArg Neg.neg (primitive_period (f := fun t => u (t,y))
        (cu.comp (continuous_id.prodMk continuous_const)) (fun t => by simp [u,p.first]) (zu y) x)
    · intro x y
      simp only [a,u,p.second,pm]
  have pb : Periodic b := by
    constructor
    · intro x y
      rfl
    · intro x y
      exact congrArg Neg.neg (primitive_period (f := fun t => v (x,t))
        (cv.comp (continuous_const.prodMk continuous_id)) pm (zv x) y)
  have ca := da.continuous
  have cb := db.continuous
  refine ⟨a,b,da,db,pa,pb,?_⟩
  intro g cg
  have dg := cg.differentiable one_ne_zero
  have cd (w : AnglePoint) : Continuous (fun q => fderiv ℝ g q w) :=
    (cg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  simp_rw [split,add_mul]
  erw [integral_add (cell_integrable (cu.mul cg.continuous))
    (cell_integrable (cv.mul cg.continuous)),
    integral_add (cell_integrable (ca.mul (cd (1,0)))) (cell_integrable (cb.mul (cd (0,1))))]
  congr 1
  · erw [integral_prod_symm _ (cell_integrable (cu.mul cg.continuous)),
      integral_prod_symm _ (cell_integrable (ca.mul (cd (1,0))))]
    apply integral_congr_ae
    filter_upwards with y
    have e := line_parts (f := fun t => u (t,y)) (cu.comp (continuous_id.prodMk continuous_const))
      (zu y) (g := fun t => g (t,y)) (h := fun t => fderiv ℝ g (t,y) (1,0))
      (fun t => (dg (t,y)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y)))
      ((cd (1,0)).comp (continuous_id.prodMk continuous_const))
    rw [intervalIntegral.integral_of_le two_pi_pos.le,
      intervalIntegral.integral_of_le two_pi_pos.le] at e
    exact e
  · erw [integral_prod _ (cell_integrable (cv.mul cg.continuous)),
      integral_prod _ (cell_integrable (cb.mul (cd (0,1))))]
    apply integral_congr_ae
    filter_upwards with x
    have e := line_parts (f := fun t => v (x,t)) (cv.comp (continuous_const.prodMk continuous_id))
      (zv x) (g := fun t => g (x,t)) (h := fun t => fderiv ℝ g (x,t) (0,1))
      (fun t => (dg (x,t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t)))
      ((cd (0,1)).comp (continuous_const.prodMk continuous_id))
    rw [intervalIntegral.integral_of_le two_pi_pos.le,
      intervalIntegral.integral_of_le two_pi_pos.le] at e
    exact e


private theorem load_lift (i : CurvedFace) (out : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (cp : IsCompact (closure (core i.R i.z)))
    {f : Plane → ℝ} (cf : ContDiff ℝ 2 f) (pf : Periodic f)
    (zero : (∫ q, f q ∂cellMeasure) = 0) :
    ∃ A : Space → Space, ContDiff ℝ 2 A ∧ HasCompactSupport A ∧
      ∀ φ : Space → ℝ, ContDiff ℝ 2 φ →
      (∫ x in (core i.R i.z)ᶜ, ⟪fieldCurl A x,gradient φ x⟫) =
        -(∫ q, f q * φ (i.toTestFace.map q) ∂cellMeasure) := by
  obtain ⟨a,b,ca,cb,pa,pb,eq⟩ := angular_parts cf pf zero
  let d := fun q => a q • ((1,0) : Plane) + b q • ((0,1) : Plane)
  let T := fun q => fderiv ℝ i.toTestFace.map q (d q)
  let u := fun q => (i.area q)⁻¹ • cross (i.N q) (T q)
  have ct : ContDiff ℝ 2 T := i.ak.fderiv.contDiff.clm_apply
    ((ca.smul contDiff_const).add (cb.smul contDiff_const))
  have cu : ContDiff ℝ 2 u := i.inv_area_smooth.smul
    ((crossBilinear.contDiff.comp i.normal_analytic.contDiff).clm_apply ct)
  have per (p q) (h : i.toTestFace.map p = i.toTestFace.map q) : u p = u q := by
    have area := i.descends i.area_periodic.first i.area_periodic.second p q h
    have ad := i.descends pa.first pa.second p q h
    have bd := i.descends pb.first pb.second p q h
    obtain ⟨m,n,rfl⟩ := i.emb.injective p q h
    have r (p) : i.toTestFace.map (p+(2*π*m,2*π*n)) = i.toTestFace.map p :=
      periodic_add_int i.emb.periodicTorus.torusMap_add_θ i.emb.periodicTorus.torusMap_add_φ p m n
    unfold u T d
    rw [area,ad,bd,i.per _ r,← fderiv_comp_add_right,funext r]
  obtain ⟨A,ca,k,ea⟩ := i.vector_trace_extension cu per
  refine ⟨A,ca,k,?_⟩
  intro φ cφ
  have cv : ContDiff ℝ 1 (φ ∘ i.toTestFace.map) := (cφ.of_le (by norm_num)).comp i.ak.contDiff
  erw [i.curl_pair out axis cp ca k cφ,eq _ cv,← integral_neg]
  apply integral_congr_ae
  filter_upwards with q
  have triple (n t v : Space) (one : ‖n‖ = 1) (perp : ⟪t,n⟫ = 0) :
      ⟪cross (cross n t) v,n⟫ = -⟪v,t⟫ := by
    have h : ⟪cross (cross n t) v,n⟫ = ⟪t,n⟫ * ⟪v,n⟫ - ⟪n,n⟫ * ⟪v,t⟫ := by
      rw [PiLp.inner_apply n n]
      simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
      ring
    rw [h,perp,real_inner_self_eq_norm_sq,one]
    ring
  change i.area q * ⟪crossBilinear (A (i.toTestFace.map q)) (gradient φ (i.toTestFace.map q)),i.N q⟫ = _
  rw [ea]
  unfold u
  rw [map_smul,smul_apply,real_inner_smul_left,crossBilinear_apply,
    triple _ _ _ (i.unit q) (i.normal q (d q)),mul_inv_cancel_left₀ (show i.area q ≠ 0 from (jac_positive i.toClockFace q).ne'),
    inner_gradient_left,fderiv_comp q (cφ.differentiable (by norm_num) _) (show DifferentiableAt ℝ i.toTestFace.map q from (i.ak q trivial).differentiableAt)]
  simp only [d,map_add,map_smul,smul_eq_mul,ContinuousLinearMap.comp_apply]


/-- The exterior weak Neumann problem for general vacuum incident data has a
unique finite-energy gradient correction, with no far-field hypothesis on I. -/
theorem incident_neumann (o : CurvedFace) (oo : o.Outward (core o.R o.z))
    (co : IsCompact (closure (core o.R o.z))) {K : Set Space}
    (inside : closure (core o.R o.z) ⊆ interior K) {I : Space → Space}
    (vac : VacuumField (interior K) I) :
    ∃! w : gradientSpace (core o.R o.z)ᶜ,
      ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        (∫ x in (core o.R o.z)ᶜ, ⟪w.val x,gradient φ x⟫) =
          -(∫ q, SmoothBoundary.flux o I q * φ (o.toTestFace.map q) ∂cellMeasure) := by
  have axis : circle 0 ∈ core o.R o.z := by
    obtain ⟨δ,pδ,r⟩ := oo
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(r _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)
  have op : IsOpen (core o.R o.z) :=
    o.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have ro : range o.toTestFace.map ⊆ closure (core o.R o.z) := by
    rw [o.closure_core_eq oo]
    exact subset_union_right
  obtain ⟨V,cv,_,eq⟩ := cut_regular co isOpen_interior inside le_rfl vac.contDiffOn
  have e : SmoothBoundary.flux o I = SmoothBoundary.flux o V := by
    funext q
    unfold SmoothBoundary.flux
    rw [(eq _ (ro (mem_range_self q))).self_of_nhds]
  have z : (∫ q, SmoothBoundary.flux o I q ∂cellMeasure) = 0 := by
    rw [e]
    have dz : EqOn (fieldDiv V) (fun _ => 0) (core o.R o.z) := by
      intro x hx
      rw [fieldDiv,(eq x (subset_closure hx)).fderiv_eq,← fieldDiv,
        vac.div_eq_zero _ (inside (subset_closure hx))]
    have t := core_gauss o oo axis co (cv.of_le (by norm_num))
    rw [setIntegral_congr_fun op.measurableSet dz,integral_zero] at t
    exact neg_eq_zero.mp t.symm
  have cf : ContDiff ℝ 2 (SmoothBoundary.flux o I) := by
    rw [e]
    exact o.area_smooth.mul ((cv.comp o.ak.contDiff).inner ℝ o.normal_analytic.contDiff)
  have same {d : Plane} (p : ∀ q, o.toTestFace.map (q+d) = o.toTestFace.map q) (q : Plane) :
      SmoothBoundary.flux o I (q+d) = SmoothBoundary.flux o I q := by
    unfold SmoothBoundary.flux
    rw [o.per _ p,p,o.descends o.area_periodic.first o.area_periodic.second _ _ (p q)]
  have pf : Periodic (SmoothBoundary.flux o I) :=
    ⟨fun a b => by simpa using same o.emb.periodicTorus.torusMap_add_θ (a,b),
     fun a b => by simpa using same o.emb.periodicTorus.torusMap_add_φ (a,b)⟩
  obtain ⟨A,ca,k,lift⟩ := load_lift o oo axis co cf pf z
  obtain ⟨v,mv,_,ev,uniq⟩ := weak_neumann (curl_L2 ca k (core o.R o.z)ᶜ)
  refine ⟨⟨v,mv⟩,fun φ c h => (ev φ c h).trans (lift φ c),?_⟩
  intro w hw
  exact Subtype.ext (uniq w.val w.property fun φ c h => (hw φ c h).trans (lift φ c).symm)


/-- The global boundary equation gives the required local zero-flux identity. -/
theorem incident_no_flux (o : CurvedFace) (oo : o.Outward (core o.R o.z))
    (co : IsCompact (closure (core o.R o.z))) {K : Set Space}
    (inside : closure (core o.R o.z) ⊆ interior K) {I : Space → Space}
    (vac : VacuumField (interior K) I) {w : gradientSpace (core o.R o.z)ᶜ}
    (hw : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        (∫ x in (core o.R o.z)ᶜ, ⟪w.val x,gradient φ x⟫) =
          -(∫ q, SmoothBoundary.flux o I q * φ (o.toTestFace.map q) ∂cellMeasure)) :
    NoFlux (core o.R o.z)ᶜ (interior K) (I + w.val) := by
  have axis : circle 0 ∈ core o.R o.z := by
    obtain ⟨δ,pδ,r⟩ := oo
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(r _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)
  have ro : range o.toTestFace.map ⊆ closure (core o.R o.z) := by
    rw [o.closure_core_eq oo]
    exact subset_union_right
  intro φ c k sub
  obtain ⟨V,cv,kv,eq⟩ := cut_regular (co.union k.isCompact) isOpen_interior
    (union_subset inside sub) le_rfl vac.contDiffOn
  have e (x : Space) : ⟪(I + w.val) x,gradient φ x⟫ =
      ⟪V x,gradient φ x⟫ + ⟪w.val x,gradient φ x⟫ := by
    rw [Pi.add_apply,inner_add_left]
    by_cases hx : x ∈ tsupport φ
    · rw [(eq x (.inr hx)).self_of_nhds]
    · simp [(notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq,Pi.zero_def]
  let D := (core o.R o.z)ᶜ
  have int (Y : Space → Space) (m : MemLp Y 2 (volume.restrict D)) :
      Integrable (fun x => ⟪Y x,gradient φ x⟫) (volume.restrict D) := by
    have g := test_gradient_mem D c k
    apply (L2.integrable_inner (𝕜 := ℝ) (m.toLp Y) (g.toLp (gradient φ))).congr
    filter_upwards [m.coeFn_toLp,g.coeFn_toLp] with x h l
    simp only [h,l]
  simp_rw [e]
  rw [integral_add (int V ((cv.continuous.memLp_of_hasCompactSupport kv).restrict _))
    (int _ (Lp.memLp w.val)),hw φ c k,add_neg_eq_zero]
  have a : ContDiff ℝ 1 φ := c.of_le (by norm_num)
  have b : ContDiff ℝ 1 V := cv.of_le (by norm_num)
  have div (x : Space) : fieldDiv (fun y => φ y • V y) x = ⟪V x,gradient φ x⟫ := by
    rw [fieldDiv_smul (a.differentiable one_ne_zero x) (b.differentiable one_ne_zero x),
      QSRank.along,real_inner_comm,inner_gradient_left]
    by_cases hx : x ∈ tsupport φ
    · rw [fieldDiv,(eq x (.inr hx)).fderiv_eq,← fieldDiv,vac.div_eq_zero x (sub hx),mul_zero,add_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul,add_zero]
  simp_rw [← div]
  erw [exterior_gauss o oo axis co (a.smul b) k.smul_right]
  apply integral_congr_ae
  filter_upwards with q
  change o.area q * ⟪φ (o.toTestFace.map q) • V (o.toTestFace.map q),o.N q⟫ = _
  rw [real_inner_smul_left,(eq _ (.inl (ro (mem_range_self q)))).self_of_nhds]
  unfold SmoothBoundary.flux
  ring

/-- A vacuum incident field on the window admits a finite-energy correction. -/
theorem incident_load (o : CurvedFace) (oo : o.Outward (core o.R o.z))
    (co : IsCompact (closure (core o.R o.z))) {K : Set Space}
    (inside : closure (core o.R o.z) ⊆ interior K) {I : Space → Space}
    (vac : VacuumField (interior K) I) :
    ∃ w : gradientSpace (core o.R o.z)ᶜ, NoFlux (core o.R o.z)ᶜ (interior K) (I + w.val) := by
  obtain ⟨w,hw,_⟩ := incident_neumann o oo co inside vac
  exact ⟨w,incident_no_flux o oo co inside vac hw⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
