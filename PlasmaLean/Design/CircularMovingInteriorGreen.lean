/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCharge
public import PlasmaLean.Design.CircularMovingDoublePotential
public import PlasmaLean.Design.CircularStackPoleBoundary

/-! # Interior Green representation without an exterior Neumann solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newtonian
open Fields Set Filter Topology MeasureTheory Metric
open Fields.QSRank Vacuum SmoothBoundary


open Construction.Flow Construction.Flow.Persist Axis Construction.Flow.PhaseData

theorem interior_flux_zero (i : CurvedFace)
    (out : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (cp : IsCompact (closure (core i.R i.z)))
    (a : HarmonicSide (core i.R i.z)) :
    ∫ q, flux i a.Y q ∂cellMeasure = 0 := by
  have op : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have h := core_gauss i out axis cp a.cy
  have eq : EqOn (fieldDiv a.Y) (fun _ => 0) (core i.R i.z) := fun x hx => a.harm x hx
  rw [setIntegral_congr_fun op.measurableSet eq,integral_zero] at h
  exact neg_eq_zero.mp h.symm

theorem interior_green (i : CurvedFace)
    (out : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (cp : IsCompact (closure (core i.R i.z)))
    (a : HarmonicSide (core i.R i.z)) :
    EqOn (fun y =>
      SmoothBoundary.cell ((a.u ∘ i.toTestFace.map) * flux i (fun x => -inverseCube (x-y))) -
      SmoothBoundary.cell (((fun x => 1 / ‖x-y‖) ∘ i.toTestFace.map) * flux i a.Y))
      (fun y => mass * a.u y) (core i.R i.z) := by
  intro y hy
  let D := core i.R i.z
  have op : IsOpen D :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  obtain ⟨δ,pd,sub⟩ := Metric.isOpen_iff.mp op y hy
  have bd (x) (hx : x ∈ Dᶜ) : δ ≤ ‖x-y‖ := by
    by_contra! h
    exact hx (sub (by rwa [mem_ball,dist_eq_norm]))
  have lim := (density_limit y a.cu.continuous).neg
  rw [neg_mul,neg_neg] at lim
  refine tendsto_nhds_unique tendsto_const_nhds (lim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds pd).filter_mono nhdsWithin_le_nhds]
    with r hr rd
  change 0 < r at hr
  let t := pole D y hr
  have eq : EqOn (fieldDiv (a.potential.pairFlux t)) (fun x => a.u x * -density y r x) D := by
    intro x hx
    rw [Potential.pair_div _ _ x hx]
    change a.u x * fieldDiv (pole D y hr).Y x - t.u x * fieldDiv a.Y x = _
    rw [pole_div,a.harm x hx,mul_zero,sub_zero]
    rfl
  have inside := core_source i out axis cp a.potential t
  have ine : (∫ x in D, fieldDiv (a.potential.pairFlux t) x) =
      ∫ x, a.u x * -density y r x := by
    rw [setIntegral_congr_fun op.measurableSet eq]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [density_zero hr (rd.le.trans (bd x hx))]
  have ef : flux i (fun x => -inverseCube (x-y)) = flux i t.Y := by
    funext q
    have m : i.toTestFace.map q ∈ Dᶜ :=
      fun h => pathComponentIn_subset h (mem_range_self q)
    simp only [flux,t,(pole_outside D y hr (rd.le.trans (bd _ m))).2]

  have ev : (fun x => 1 / ‖x-y‖) ∘ i.toTestFace.map = t.u ∘ i.toTestFace.map := by
    funext q
    have m : i.toTestFace.map q ∈ Dᶜ :=
      fun h => pathComponentIn_subset h (mem_range_self q)
    exact (pole_outside D y hr (rd.le.trans (bd _ m))).1.symm
  rw [ef,ev]
  rw [ine] at inside
  exact inside.symm

open Forms Construction.Flow
theorem boundary_deriv_inside (i : CurvedFace) (a : HarmonicSide (core i.R i.z))
    (μ : ℝ) (y u v : Space) (off : y ∉ range i.toTestFace.map) :
    HasDerivAt (fun t =>
      SmoothBoundary.cell ((a.u ∘ i.toTestFace.map) * flux i (fun x => -inverseCube (x-poleLine μ y u v t))) -
      SmoothBoundary.cell (((fun x => 1 / ‖x-poleLine μ y u v t‖) ∘ i.toTestFace.map) * flux i a.Y))
      (SmoothBoundary.cell ((a.u ∘ i.toTestFace.map) * flux i (dipole μ y u v)) -
        SmoothBoundary.cell ((dipolePotential μ y u v ∘ i.toTestFace.map) * flux i a.Y)) 0 := by
  let l := poleLine μ y u v
  have e : l 0 = y := by simp [l,poleLine]
  have cl : Continuous l := continuous_iff_continuousAt.mpr
    fun t => (pole_deriv μ y u v t).continuousAt
  have near : ∀ᶠ t in 𝓝 (0:ℝ), ∀ q, i.toTestFace.map q ≠ l t := by
    have h : l 0 ∈ (range i.toTestFace.map)ᶜ := by rw [e]; exact off
    have ck : IsClosed (range i.toTestFace.map) :=
      i.emb.periodicTorus.isCompact_range_torusMap.isClosed
    filter_upwards [cl.continuousAt.eventually (ck.isOpen_compl.mem_nhds h)] with t ht
    exact fun q eq => ht ⟨q,eq⟩
  have cf := flux_cont i a.cy.continuous
  have ca : Continuous i.area := jac_cont i.toClockFace
  have cu := a.cu.continuous.comp i.ak.continuous
  have fst := cell_deriv
    (f := fun t => (a.u ∘ i.toTestFace.map) * flux i (fun x => -inverseCube (x-l t)))
    (g := fun t => (a.u ∘ i.toTestFace.map) * flux i (dipole μ (l t) u v))
  have snd := cell_deriv
    (f := fun t => ((fun x => 1 / ‖x-l t‖) ∘ i.toTestFace.map) * flux i a.Y)
    (g := fun t => (dipolePotential μ (l t) u v ∘ i.toTestFace.map) * flux i a.Y)
  rw [e] at fst snd
  apply HasDerivAt.sub
  · apply fst
    · filter_upwards [near] with t ht
      apply cu.mul
      exact ca.mul ((continuous_iff_continuousAt.mpr fun q =>
        ((inverseCube_contDiffOn.contDiffAt
          (isOpen_ne.mem_nhds (sub_ne_zero.mpr (ht q)))).continuousAt.comp
            (f := fun q => i.toTestFace.map q - l t)
            ((i.ak.continuous.continuousAt (x := q)).sub continuousAt_const)).neg).inner i.cn)
    · filter_upwards [near] with t ht
      intro q
      have h := (pole_vector μ y u v _ (ht q)).inner ℝ (hasDerivAt_const t (i.N q))
      simp only [inner_zero_right,zero_add] at h
      exact (h.const_mul (i.area q)).const_mul (a.u (i.toTestFace.map q))
    · filter_upwards [near] with t ht
      intro q
      exact (cu.comp continuous_snd).continuousAt.mul ((ca.comp continuous_snd).continuousAt.mul
        ((moving_dipole_cont i μ y u v t q (ht q)).inner (i.cn.comp continuous_snd).continuousAt))
  · apply snd
    · filter_upwards [near] with t ht
      have h : Continuous (fun q => 1 / ‖i.toTestFace.map q-l t‖) :=
        continuous_const.div (i.ak.continuous.sub continuous_const).norm
          (fun q => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ht q)))
      exact h.mul cf
    · filter_upwards [near] with t ht
      exact fun q => (pole_scalar μ y u v _ (ht q)).mul_const _
    · filter_upwards [near] with t ht
      exact fun q => (moving_scalar_cont i μ y u v t q (ht q)).mul
        (cf.comp continuous_snd).continuousAt


open scoped RealInnerProductSpace

theorem interior_green_gradient (i : CurvedFace)
    (out : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (cp : IsCompact (closure (core i.R i.z)))
    (a : HarmonicSide (core i.R i.z)) {y : Space} (hy : y ∈ core i.R i.z) :
    mass • a.Y y = ∫ q, (a.u (i.toTestFace.map q) * i.area q) •
      (fderiv ℝ inverseCube (i.toTestFace.map q - y)) (i.N q) -
      (flux i a.Y q) • inverseCube (i.toTestFace.map q - y) ∂cellMeasure := by
  have off : y ∉ range i.toTestFace.map := fun h => pathComponentIn_subset hy h
  have n (q) : i.toTestFace.map q ≠ y := fun e => off ⟨q,e⟩
  have op : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  let G := fun q => (a.u (i.toTestFace.map q) * i.area q) •
      (fderiv ℝ inverseCube (i.toTestFace.map q - y)) (i.N q) -
      (flux i a.Y q) • inverseCube (i.toTestFace.map q - y)
  have dc : Continuous (fun q => fderiv ℝ inverseCube (i.toTestFace.map q-y)) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    have df := (inverseCube_contDiffOn.contDiffAt
      (isOpen_ne.mem_nhds (sub_ne_zero.mpr (n q)))).continuousAt_fderiv (by simp)
    exact df.comp (f := fun q => i.toTestFace.map q-y)
      (i.ak.continuous.continuousAt.sub continuousAt_const)
  have cc : Continuous (fun q => inverseCube (i.toTestFace.map q-y)) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    exact (inverseCube_contDiffOn.contDiffAt
      (isOpen_ne.mem_nhds (sub_ne_zero.mpr (n q)))).continuousAt.comp
        (f := fun q => i.toTestFace.map q-y) (i.ak.continuous.continuousAt.sub continuousAt_const)
  have cu := a.cu.continuous.comp i.ak.continuous
  have ca : Continuous i.area := jac_cont i.toClockFace
  have cf := flux_cont i a.cy.continuous
  have cg : Continuous G := ((cu.mul ca).smul (dc.clm_apply i.cn)).sub (cf.smul cc)
  let Z := ∫ q, G q ∂cellMeasure
  change mass • a.Y y = Z
  have get (u v : Space) : ⟪cross u v,mass • a.Y y⟫ = ⟪cross u v,Z⟫ := by
    have e : poleLine (-4) y u v 0 = y := by simp [poleLine]
    have der := pole_deriv (-4) y u v 0
    have da : HasFDerivAt a.u (fderiv ℝ a.u y) (poleLine (-4) y u v 0) := by
      rw [e]
      exact (a.cu.differentiable one_ne_zero y).hasFDerivAt
    have rhs := (da.comp_hasDerivAt (f := poleLine (-4) y u v) 0 der).const_mul mass
    have near := der.continuousAt.eventually (op.mem_nhds
      (show poleLine (-4) y u v 0 ∈ core i.R i.z by rw [e]; exact hy))
    have eq := (boundary_deriv_inside i a (-4) y u v off).unique
      (rhs.congr_of_eventuallyEq (near.mono fun _ ht => interior_green i out axis cp a ht))
    have one : -(-4:ℝ)/4 = 1 := by norm_num
    rw [a.grad y hy,poleDirection,one,one_smul] at eq
    have d1 : Continuous ((a.u ∘ i.toTestFace.map) * flux i (dipole (-4) y u v)) := by
      apply cu.mul
      apply ca.mul
      refine Continuous.inner ?_ i.cn
      have form : (fun q => dipole (-4) y u v (i.toTestFace.map q)) =
          (fun q => fderiv ℝ inverseCube (i.toTestFace.map q-y) (cross u v)) := by
        funext q
        rw [dipole_value (-4) _ _ _ (n q),one,one_smul]
      rw [form]
      exact dc.clm_apply continuous_const
    have d2 : Continuous ((dipolePotential (-4) y u v ∘ i.toTestFace.map) * flux i a.Y) :=
      (continuous_const.mul (cc.inner continuous_const)).mul cf
    rw [cell_eq d1,cell_eq d2,← integral_sub (cell_integrable d1) (cell_integrable d2)] at eq
    unfold Z
    rw [real_inner_smul_right,real_inner_comm,← eq,← integral_inner (charge_integrable cg)]
    apply integral_congr_ae
    filter_upwards with q
    simp only [G,Pi.mul_apply,Function.comp_apply,SmoothBoundary.flux,dipolePotential,
      dipole_value (-4) _ _ _ (n q),one,one_smul,one_mul,inner_sub_right,real_inner_smul_right,
      fderiv_inverseCube_symm (sub_ne_zero.mpr (n q)),
      real_inner_comm (cross u v) (inverseCube (i.toTestFace.map q-y))]
    ring
  ext k
  fin_cases k
  · simpa [coordVec,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three] using get (coordVec 1) (coordVec 2)
  · simpa [coordVec,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three] using get (coordVec 2) (coordVec 0)
  · simpa [coordVec,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three] using get (coordVec 0) (coordVec 1)

end PlasmaLean.Circular.CoilControl.Newtonian
