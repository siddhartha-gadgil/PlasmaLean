/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakLate
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLowPhase

/-! # Passing common momentum bounds through the column construction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Sheet
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer Flight Flight.Species
open scoped ENNReal
open scoped RealInnerProductSpace ContDiff
open Average (Spacetime)
open Change
namespace Coordinates

variable
    {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ}


open GraphMetric.SheetRun

variable {A : ℝ}
    (late : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ∀ᵐ y ∂Species.ν,
      A < ‖y.2.2‖ → r.f ((r.z ∘ r.φ) n) t y = 0)
include late

theorem sample_off_rep (i : Fin 6) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space, ∀ᶠ n in atTop, ∀ᵐ p : Space,
      A < ‖p‖ →
      centered r.F (fun _ => 0) r.z i (r.φ n) (WithLp.toLp 2 (t,x)) p = 0 := by
  let a := r.z ∘ r.φ
  have j : ∀ᶠ n in atTop, ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space, ∀ᵐ p : Space,
      A < ‖p‖ →
      centered r.F (fun _ => 0) r.z i (r.φ n) (WithLp.toLp 2 (t,x)) p = 0 := by
    filter_upwards [late,r.full] with n cost stop
    have u := r.sample.represents i (a n)
    rw [show r.t (a n) = T from stop.1] at u
    filter_upwards [u,ae_restrict_mem measurableSet_Ioc] with t ht tm
    filter_upwards [ht,Measure.ae_ae_of_ae_prod (cost t (Ioc_subset_Icc_self tm))] with x hx h
    filter_upwards [hx,species_ae h i] with p hp k h'
    simp only [centered,Pulse.move,show Pulse.offset 0 = 0 from rfl,add_zero]
    exact hp.trans (k h')
  obtain ⟨N,h⟩ := eventually_atTop.1 j
  filter_upwards [ae_all_iff.mpr (fun n : Set.Ici N => h n n.property)] with t ht
  filter_upwards [ae_all_iff.mpr ht] with x hx
  exact eventually_atTop.2 ⟨N,fun n hn => hx ⟨n,hn⟩⟩

theorem sample_off_run (i : Fin 6) :
    ∀ᵐ y ∂(volume.restrict (Ioc 0 T)).prod (volume : Measure Space),
    ∀ᵐ p ∂Average.ν L, A < ‖p‖ →
      r.g i (WithLp.toLp 2 y) p = 0 := by
  let φ (p : Space) := min 1 (max 0 (‖p‖-A))
  have m : Measurable (fun w : (ℝ × Space) × Space => r.g i (WithLp.toLp 2 w.1) w.2) :=
    (r.sample.bound i).1.comp (Measurable.prodMk
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm.continuous.measurable.comp
        measurable_fst) measurable_snd)
  have ms : MeasurableSet {w : (ℝ × Space) × Space | A < ‖w.2‖ →
      r.g i (WithLp.toLp 2 w.1) w.2 = 0} := by
    simp only [imp_iff_not_or]
    exact (measurableSet_lt measurable_const measurable_snd.norm).compl.union
      (measurableSet_eq_fun m measurable_const)
  let μ := volume.restrict (Ioc (0:ℝ) T)
  have mp := measurePreserving_prodAssoc μ (volume : Measure Space) (Average.ν L)
  refine Measure.ae_ae_of_ae_prod (p:=fun w : (ℝ × Space) × Space => A < ‖w.2‖ → r.g i (WithLp.toLp 2 w.1) w.2 = 0) ?_
  refine mp.quasiMeasurePreserving.ae (p:=fun z => A < ‖z.2.2‖ → r.g i (WithLp.toLp 2 (z.1,z.2.1)) z.2.2 = 0) ?_
  apply (Measure.ae_prod_iff_ae_ae (ms.preimage (mp.symm _).measurable)).mpr
  filter_upwards [sample_off_rep r late i,r.sample.allTimes] with t h q
  apply (Measure.ae_prod_iff_ae_ae ((ms.preimage (mp.symm _).measurable).preimage ((measurable_const (a:=t)).prodMk measurable_id))).mpr
  filter_upwards [h,q] with x j hx
  let y := WithLp.toLp 2 (t,x)
  have c : Continuous φ := by unfold φ; fun_prop
  have z : Kernel.Local.average (Average.ν L) φ (r.g i) y = 0 := by
    apply tendsto_nhds_unique ((hx i φ c).comp r.mono.tendsto_atTop)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [j] with n hn
    symm
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae hn] with p hp
    by_cases a : A < ‖p‖
    · rw [hp a,mul_zero]; rfl
    rw [show φ p = 0 by unfold φ; simp [max_eq_left (sub_nonpos.mpr (not_lt.mp a))],zero_mul]; rfl
  have pr := (r.sample.bound i).2 y
  have m' : Measurable (r.g i y) := (r.sample.bound i).1.comp ((measurable_const (a:=y)).prodMk measurable_id)
  have : IsFiniteMeasure (Average.ν L) := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have pos (p : Space) : 0 ≤ φ p := by unfold φ; positivity
  have int : Integrable (fun p => φ p * r.g i y p) (Average.ν L) := by
    apply Integrable.of_bound (c.measurable.mul m').aestronglyMeasurable r.C
    filter_upwards with p
    rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg (pos p) (pr p).1)]
    exact (mul_le_of_le_one_left (pr p).1 (min_le_left _ _)).trans (pr p).2
  filter_upwards [(integral_eq_zero_iff_of_nonneg
    (fun p => mul_nonneg (pos p) (pr p).1) int).mp z] with p hp h
  exact (mul_eq_zero.mp hp).resolve_left (ne_of_gt (lt_min zero_lt_one
    (lt_max_of_lt_right (sub_pos.mpr h))))

theorem sample_off_line (i : Fin 6) :
    ∀ᵐ y ∂Planar.slab T, ∀ᵐ p : Space, A < ‖p‖ →
      cellsOf L (linePhase r.b r.g) y (i,p) = 0 := by
  apply r.symm.transfer r.sample.bound
    (p:=fun _ u => ∀ᵐ p : Space, A < ‖p‖ → u (i,p) = 0)
  · intro _ _
    exact (species_ae (Lp.coeFn_zero ℝ 1 Species.μ) i).mono fun _ h _ => h
  filter_upwards [sample_off_run r late i,slab_cartesian r.sample.observations.limit] with x h b _
  filter_upwards [species_ae b.cell i,(ae_restrict_iff' measurableSet_closedBall).mp h]
    with p j eq large
  rw [show cellsOf L r.g (WithLp.toLp 2 x) (i,p) = _ from j]
  by_cases hp : p ∈ closedBall (0:Space) L
  · simp [crop,allSlots,hp,eq hp large]
  simp [crop,allSlots,hp]

variable (c : Coordinates)
theorem sample_off_slab (i : Fin 6) :
    ∀ᵐ x ∂volume.restrict (Pulse.slab T), ∀ᵐ p : Space,
      A < ‖p‖ → c.phase r i x p = 0 := by
  filter_upwards [c.normal_ae (sample_off_line r late i)] with x hx
  filter_upwards [c.slot_ae r x i,rotate_slot c.O (cellsOf L (linePhase r.b r.g)
    (c.normalPoint x)) i,c.O.measurePreserving.quasiMeasurePreserving.ae hx] with p e a h hp
  rw [e,a]
  exact h (by rwa [c.O.norm_map])


end Coordinates
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Sheet
