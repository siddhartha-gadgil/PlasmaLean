/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFamily
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Volume beta for the corrected winding and the fixed conducting wall

The first pressure jump forces a nonzero shell trace. A point of the inner
surface accessible from the open shell gives a positive-volume patch where
the field stays nonzero. Pure geometric dilation multiplies both integrals
by the same cubic factor. This proves the volume beta assertion in N-470,
§§1 and 7, for the fields selected by the common winding theorem.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open PhaseData Axis Forms CoilControl CoilControl.SmoothBoundary
open CurvedFace Frequency

/-- The pressure to magnetic energy ratio on a plasma region, with permeability μ. -/
def volumeBeta (μ : ℝ) (Ω : Set Space) (P : Space → ℝ) (X : Space → Space) : ℝ :=
  2 * μ * (∫ x in Ω, P x) / (∫ x in Ω, ‖X x‖ ^ 2)

/-- Both integrals in the beta ratio exist and are strictly positive. -/
structure PositiveVolumeBeta (μ : ℝ) (Ω : Set Space) (P : Space → ℝ)
    (X : Space → Space) : Prop where
  permeability : 0 < μ
  measurable : MeasurableSet Ω
  pressure_integrable : IntegrableOn P Ω volume
  magnetic_integrable : IntegrableOn (fun x => ‖X x‖ ^ 2) Ω volume
  pressure_pos : 0 < ∫ x in Ω, P x
  magnetic_pos : 0 < ∫ x in Ω, ‖X x‖ ^ 2

section Scaling

variable {μ L : ℝ} {Ω : Set Space} {P : Space → ℝ} {X : Space → Space}

/-- The real quotient is positive, with the denominator certified nonzero. -/
theorem PositiveVolumeBeta.pos (h : PositiveVolumeBeta μ Ω P X) :
    0 < volumeBeta μ Ω P X :=
  div_pos (mul_pos (mul_pos two_pos h.permeability) h.pressure_pos) h.magnetic_pos

/-- The denominator condition excludes a zero magnetic field on the plasma. -/
theorem PositiveVolumeBeta.field_nonzero (h : PositiveVolumeBeta μ Ω P X) :
    ∃ x ∈ Ω, X x ≠ 0 := by
  by_contra! van
  have z : (∫ x in Ω, ‖X x‖ ^ 2) = ∫ _ in Ω, (0 : ℝ) := by
    refine setIntegral_congr_fun h.measurable ?_
    intro x hx
    simp [van x hx]
  exact h.magnetic_pos.ne' (by simpa using z)

/-- A vanishing field gives the formal quotient zero and fails the beta conditions. -/
theorem volumeBeta_zero_field :
    volumeBeta μ Ω P 0 = 0 ∧ ¬ PositiveVolumeBeta μ Ω P 0 := by
  refine ⟨by simp [volumeBeta], fun h => ?_⟩
  obtain ⟨x, -, hx⟩ := h.field_nonzero
  exact hx rfl

/-- Unit pressure and a uniform unit field on a solid ball give beta two
at unit permeability, checking the normalization on a positive volume. -/
theorem volumeBeta_unit_ball :
    let U := Metric.ball (0 : Space) 1
    let B := fun _ : Space => (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Space)
    PositiveVolumeBeta 1 U (fun _ => 1) B ∧ volumeBeta 1 U (fun _ => 1) B = 2 := by
  intro U B
  have vm : 0 < volume.real U :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have ip : IntegrableOn (fun _ => (1 : ℝ)) U volume :=
    (continuousOn_const.integrableOn_compact
      (isCompact_closedBall (0 : Space) 1)).mono_set Metric.ball_subset_closedBall
  refine ⟨⟨one_pos, Metric.isOpen_ball.measurableSet, ip, ?_, ?_, ?_⟩, ?_⟩
  · simpa [B] using ip
  · simpa [setIntegral_const] using vm
  · simpa [B, setIntegral_const] using vm
  · simp [volumeBeta, B, mul_div_cancel_right₀ _ vm.ne']

/-- Transport of integrability and the exact three-dimensional volume factor. -/
theorem integrable_setIntegral_dilate {f : Space → ℝ} (hΩ : MeasurableSet Ω)
    (hf : IntegrableOn f Ω volume) (hL : 0 < L) :
    IntegrableOn (fun x => f (L⁻¹ • x)) ((fun x => L • x) '' Ω) volume ∧
    (∫ x in (fun x => L • x) '' Ω, f (L⁻¹ • x)) = L ^ 3 * (∫ x in Ω, f x) := by
  have e : (fun x : Space => L • x) '' Ω = (fun x : Space => L⁻¹ • x) ⁻¹' Ω :=
    congrFun (image_eq_preimage_of_inverse (inv_smul_smul₀ hL.ne') (smul_inv_smul₀ hL.ne')) Ω
  rw [e]
  have me : MeasurableSet ((fun x : Space => L⁻¹ • x) ⁻¹' Ω) := hΩ.preimage (by fun_prop)
  have eq : ((fun x : Space => L⁻¹ • x) ⁻¹' Ω).indicator (fun x => f (L⁻¹ • x)) =
      fun x => Ω.indicator f (L⁻¹ • x) := rfl
  rw [← integrable_indicator_iff me, ← integral_indicator me, eq,
    Measure.integral_comp_inv_smul_of_nonneg volume _ hL.le, integral_indicator hΩ,
    show Module.finrank ℝ Space = 3 from finrank_euclideanSpace_fin, smul_eq_mul]
  exact ⟨(hf.integrable_indicator hΩ).comp_smul (inv_ne_zero hL.ne'), rfl⟩

/-- Pure geometric dilation preserves both strictly positive, finite integrals
up to the same factor, so the ratio has exactly its original value. -/
theorem PositiveVolumeBeta.dilate (h : PositiveVolumeBeta μ Ω P X) (hL : 0 < L) :
    PositiveVolumeBeta μ ((fun x => L • x) '' Ω) (fun x => P (L⁻¹ • x))
      (fun x => X (L⁻¹ • x)) ∧
    volumeBeta μ ((fun x => L • x) '' Ω) (fun x => P (L⁻¹ • x))
      (fun x => X (L⁻¹ • x)) = volumeBeta μ Ω P X := by
  obtain ⟨ip, ep⟩ := integrable_setIntegral_dilate h.measurable h.pressure_integrable hL
  obtain ⟨ib, eb⟩ := integrable_setIntegral_dilate h.measurable h.magnetic_integrable hL
  have pl := pow_pos hL 3
  refine ⟨⟨h.permeability, ?_, ip, ib, ?_, ?_⟩, ?_⟩
  · exact h.measurable.const_smul₀ L
  · exact ep.symm ▸ mul_pos pl h.pressure_pos
  · exact eb.symm ▸ mul_pos pl h.magnetic_pos
  · unfold volumeBeta
    rw [ep, eb, mul_left_comm, mul_div_mul_left _ _ pl.ne']

end Scaling

variable {K : Set Space} {l μ p q b : ℝ} {j : Jet K 0}
    {A B G F : AnglePoint → Space} {v : TraceVacuum l j A B G F} {H : Space → Space}

/-- A piecewise continuous scalar observable is integrable over the two plasma cells,
regardless of its continuation outside the plasma. -/
private theorem plasma_integrable (v : TraceVacuum l j A B G F)
    {f fi fo : Space → ℝ} (ci : ContinuousOn fi (closure (core v.R v.z)))
    (co : ContinuousOn fo (closure (core v.S v.w) \ core v.R v.z))
    (ei : EqOn fi f (core v.R v.z)) (eo : EqOn fo f (core v.S v.w \ core v.R v.z)) :
    IntegrableOn f (core v.S v.w) volume := by
  rw [← sdiff_union_of_subset v.dom.nested, integrableOn_union]
  refine ⟨?_, ((ci.integrableOn_compact v.dom.ci).mono_set subset_closure).congr_fun
    ei v.dom.oi.measurableSet⟩
  exact ((co.integrableOn_compact (v.dom.co.diff v.dom.oi)).mono_set
    (sdiff_subset_sdiff_left subset_closure)).congr_fun eo
    (v.dom.oo.measurableSet.diff v.dom.oi.measurableSet)

/-- A shell-side accessible point on the inner torus. The closed inner cell has
nonempty frontier because it is compact, proper and nonempty. -/
private theorem accessible_inner_trace (v : TraceVacuum l j A B G F)
    (ha : circle 0 ∈ core v.R v.z) :
    ∃ r, torusMap v.R v.z r ∈ frontier (closure (core v.R v.z)) := by
  obtain ⟨x, hx⟩ := nonempty_frontier_iff.mpr
    ⟨⟨_, subset_closure ha⟩, v.dom.ci.ne_univ⟩
  have hd := frontier_closure_subset hx
  rw [v.dom.oi.frontier_eq] at hd
  have hr : x ∈ range (torusMap v.R v.z) := by
    by_contra hn
    have ho := v.dom.inner.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl
    have inC : x ∈ (range (torusMap v.R v.z))ᶜ := hn
    obtain ⟨y, hy, hc⟩ := mem_closure_iff_nhds.mp hd.1 _
      ((ho.pathComponentIn x).mem_nhds (mem_pathComponentIn_self inC))
    exact hd.2 (JoinedIn.trans hc (JoinedIn.symm hy))
  obtain ⟨r, rfl⟩ := hr
  exact ⟨r, hx⟩

/-- A positive pressure drop forces a nonzero field on an open patch strictly
inside the shell. No pointwise assumption on the core field is needed. -/
theorem AtPressure.shell_field_ne (h : AtPressure μ p q v H) (hp : 0 < μ) (pq : q < p) :
    ∃ y : Space, ∀ᶠ z in 𝓝 y,
      z ∈ core v.S v.w \ closure (core v.R v.z) ∧ v.field H z ≠ 0 := by
  obtain ⟨r, hr⟩ := accessible_inner_trace v h.2.1
  have hd := frontier_closure_subset hr
  rw [v.dom.oi.frontier_eq] at hd
  have ho := v.nested hd.1
  have hg : v.G (torusMap v.R v.z r) ≠ 0 := by
    rw [v.trace₂]
    refine smul_ne_zero h.1.ne' ?_
    have jmp := h.2.2.2.1 r
    have pos : 0 < 2 * (μ * (p - q) / l ^ 2) :=
      mul_pos two_pos (div_pos (mul_pos hp (sub_pos.mpr pq)) (pow_pos h.1 2))
    intro hb
    rw [hb, norm_zero] at jmp
    nlinarith [sq_nonneg ‖A r‖]
  have cg : ∀ x ∈ core v.S v.w \ core v.R v.z, ContinuousAt v.G x :=
    fun _ hx => v.shellVac.contDiffOn.continuousOn.continuousAt
      (v.shellVac.isOpen.mem_nhds (v.dom.middle ⟨subset_closure hx.1, hx.2⟩))
  rw [frontier_eq_closure_inter_closure] at hr
  obtain ⟨y, ⟨yo, yn⟩, ye⟩ := mem_closure_iff_nhds.mp hr.2 _
    (inter_mem (v.dom.oo.mem_nhds ho) ((cg _ ⟨ho, hd.2⟩).eventually_ne hg))
  have cy := cg y ⟨yo, fun yin => ye (subset_closure yin)⟩
  refine ⟨y, ?_⟩
  filter_upwards [v.dom.oo.mem_nhds yo, isClosed_closure.isOpen_compl.mem_nhds ye,
    cy.eventually_ne yn] with z zo ze zn
  refine ⟨⟨zo, ze⟩, ?_⟩
  have zi : z ∉ core v.R v.z := fun zin => ze (subset_closure zin)
  simpa [TraceVacuum.field, zi, zo] using zn

/-- Positive finite volume beta follows already from the pressure equations
before imposing wall stability or selecting any particular winding. -/
theorem AtPressure.positiveVolumeBeta (h : AtPressure μ p q v H) (hp : 0 < μ)
    (pq : q < p) (qh : 0 < q) :
    PositiveVolumeBeta μ (core v.S v.w) (v.pressure p q) (v.field H) := by
  have ip : IntegrableOn (v.pressure p q) (core v.S v.w) volume := by
    refine plasma_integrable v (fi := fun _ => p) (fo := fun _ => q)
      continuousOn_const continuousOn_const ?_ ?_
    · intro x hx
      simp [TraceVacuum.pressure, hx]
    · intro x hx
      simp [TraceVacuum.pressure, hx.1, hx.2]
  have ib : IntegrableOn (fun x => ‖v.field H x‖ ^ 2) (core v.S v.w) volume := by
    refine plasma_integrable v (fi := fun x => ‖v.F x‖ ^ 2) (fo := fun x => ‖v.G x‖ ^ 2)
      ((v.coreVac.contDiffOn.continuousOn.mono v.dom.first).norm.pow 2)
      ((v.shellVac.contDiffOn.continuousOn.mono v.dom.middle).norm.pow 2) ?_ ?_
    · intro x hx
      simp [TraceVacuum.field, hx]
    · intro x hx
      simp [TraceVacuum.field, hx.1, hx.2]
  refine ⟨hp, v.dom.oo.measurableSet, ip, ib, ?_, ?_⟩
  · have pos : ∀ x ∈ core v.S v.w, 0 < v.pressure p q x := by
      intro x hx
      by_cases hi : x ∈ core v.R v.z
      · simpa [TraceVacuum.pressure, hi] using qh.trans pq
      · simpa [TraceVacuum.pressure, hi, hx] using qh
    have nn : 0 ≤ᵐ[volume.restrict (core v.S v.w)] v.pressure p q :=
      (ae_restrict_mem v.dom.oo.measurableSet).mono fun x hx => (pos x hx).le
    refine (setIntegral_pos_iff_support_of_nonneg_ae nn ip).mpr ?_
    refine lt_of_lt_of_le (v.dom.oo.measure_pos volume ⟨_, v.dom.nested h.2.1⟩) (measure_mono ?_)
    exact fun x hx => ⟨(pos x hx).ne', hx⟩
  · refine (setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall (fun x => sq_nonneg ‖v.field H x‖)) ib).mpr ?_
    obtain ⟨y, hy⟩ := h.shell_field_ne hp pq
    apply volume.measure_pos_of_mem_nhds (x := y)
    filter_upwards [hy] with z hz
    exact ⟨pow_ne_zero 2 (norm_ne_zero_iff.mpr hz.2), hz.1.1⟩

/-- The volume beta for the corrected fields of a stable conducting wall,
on the exact dilation used by SpatialFamily. -/
theorem WallData.volumeBeta_dilate {i o : CurvedFace} {U V D W : Set Space}
    {Ψ : Space ≃ₜ Space} {C L : ℝ} (w : WallData v H μ p q b i o U V D W Ψ C)
    (hp : 0 < μ) (pq : q < p) (qh : 0 < q) (hL : 0 < L) :
    let Ω := core v.S v.w
    let ΩL := (fun x => L • x) '' Ω
    let PL := fun x => v.pressure p q (L⁻¹ • x)
    let XL := fun x => v.field H (L⁻¹ • x)
    PositiveVolumeBeta μ ΩL PL XL ∧ 0 < volumeBeta μ ΩL PL XL ∧
    volumeBeta μ ΩL PL XL = volumeBeta μ Ω (v.pressure p q) (v.field H) := by
  obtain ⟨scaled, eq⟩ := (w.pressure.positiveVolumeBeta hp pq qh).dilate hL
  exact ⟨scaled, scaled.pos, eq⟩

/-- The positive beta certificate for the same pressure and field as the
weak equilibrium, with no auxiliary winding or wall choices. -/
abbrev PlasmaBeta (μ p q : ℝ) : CoilRequirement := fun v H =>
  PositiveVolumeBeta μ (core v.S v.w) (v.pressure p q) (v.field H)

/-- The existing wall witness suffices at every strictly ordered positive pressure pair. -/
theorem StableWall.plasmaBeta (h : StableWall μ p q b v H)
    (hp : 0 < μ) (pq : q < p) (qh : 0 < q) : PlasmaBeta μ p q v H := by
  obtain ⟨_, _, _, _, _, _, _, _, w⟩ := h
  exact w.pressure.positiveVolumeBeta hp pq qh

/-- Simultaneous selection of finite windings, all-mode wall stability and positive beta. -/
theorem coil_wall_beta (μ p q τ b : ℝ) (hp : 0 < μ) (pq : q < p)
    (qh : 0 < q) (pt : 0 < τ) (pb : 0 < b) :
    WeakCoilFamily μ p q τ (fun v H => StableWall μ p q b v H ∧ PlasmaBeta μ p q v H) := by
  obtain ⟨C, hc, hd⟩ := stable_wall_choice hp (qh.trans pq).le qh.le pb
  exact coil_weak_select μ p q τ hp pq qh pt hc
    (hd.and_pressure (extra := PlasmaBeta μ p q) (fun _ _ h => h.positiveVolumeBeta hp pq qh))

/-- The retained-ash cells, windings, stable wall and positive beta belong
to a single family at the calibrated pressures. -/
theorem coil_wall_retained_beta (μ τ b : ℝ) (hp : 0 < μ) (pt : 0 < τ) (pb : 0 < b) :
    WithRetention μ τ (fun v H => StableWall μ 480652.9902 432587.69118 b v H ∧
      PlasmaBeta μ 480652.9902 432587.69118 v H) := by
  obtain ⟨C, hc, hd⟩ := stable_wall_choice hp (p := 480652.9902) (q := 432587.69118)
    (by norm_num) (by norm_num) pb
  exact coil_retained_select μ τ hp pt hc
    (hd.and_pressure (extra := PlasmaBeta μ 480652.9902 432587.69118)
      (fun _ _ h => h.positiveVolumeBeta hp (by norm_num) (by norm_num)))

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
