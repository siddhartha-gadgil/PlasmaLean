/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorCurrent
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorKernel
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothMagnetic
public import PlasmaLean.Design.CircularMovingGraphRelBackgroundState
public import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-! # Squared phase distance on damped cones -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Exterior
open Pulse.Exterior
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

variable {m q : Fin 6 → ℝ} {L h : ℝ} {k : MaxwellGroup.Kernel}

theorem dist_pos (u v : Cell) : 0 ≤ distSq u v :=
  integral_nonneg fun _ => sq_nonneg _

theorem flow_pos (q : Fin 6 → ℝ) (L : ℝ) : 0 ≤ flowCost q L :=
  integral_nonneg fun _ => sq_nonneg _

theorem current_bound (pm : ∀ i, 0 < m i) {w : Total} {V : Cell}
    {M : ℝ} (a : Box M w) (b : MemLp (⇑V) 2 Species.μ)
    (p : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → w z = 0)
    (r : confined L V) (z : cellFlow m q V = 0) :
    ∀ᵐ x, ‖current m q pm w x‖^2 ≤ distSq (atPoint w x) V * flowCost q L := by
  filter_upwards [current_eq m q pm w,RelFiber.curry_box ENNReal.one_ne_top a,
    RelFiber.curry_ae ENNReal.one_ne_top w,Measure.ae_ae_of_ae_prod p] with x j d e o
  have u : current m q pm w x = cellFlow m q (atPoint w x) := by
    rw [j,cellFlow]
    apply integral_congr_ae
    filter_upwards [e] with y i
    exact congrArg (· • Species.weight m q y) i.symm
  rw [u]
  apply flow_le pm (box_square d) b _ r z
  filter_upwards [e,o] with y j k a
  exact j.trans (k a)

theorem shell_cost (pm : ∀ i, 0 < m i) {w : Total} {V : Cell}
    {M : ℝ} (a : Box M w) (b : MemLp (⇑V) 2 Species.μ)
    (p : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → w z = 0)
    (r : confined L V) (z : cellFlow m q V = 0) (c : Space) (R s : ℝ)
    (unit : k.UnitAt h) (ψ : Space → ℝ) (pn : ∀ x, 0 ≤ ψ x)
    (j : Integrable (fun x => distSq (atPoint w x) V * ψ x))
    (inr : ∀ x ∈ ball c s, ψ x = 1) :
    ‖localization c R (k.source (current m q pm w))‖^2 ≤
      (∫ x, distSq (atPoint w x) V * ψ x) * flowCost q L +
      volume.real (ball c (R+h) \ ball c s) * (CapLocal.ceiling q M L)^2 := by
  let J := current m q pm w
  have l := (CapLocal.bounded_moments m q pm a p).mono fun x g => g.2
  have i : IsFiniteMeasure (volume.restrict (ball c (R+h))) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have j' : MemLp (⇑J) 2 (volume.restrict (ball c (R+h))) :=
    (memLp_const (CapLocal.ceiling q M L)).mono'
      (Lp.aestronglyMeasurable J).restrict (ae_restrict_of_ae l)
  refine (source_local unit c R J j').trans ?_
  let A := ball c (R+h) \ ball c s
  have ma : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
  have ai : IntegrableOn (fun _ => (CapLocal.ceiling q M L)^2) A :=
    integrableOn_const (measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne)
  rw [← integral_indicator measurableSet_ball,← integral_mul_const,
    ← smul_eq_mul,← setIntegral_const,← integral_indicator ma,
    ← integral_add (j.mul_const _) (ai.integrable_indicator ma)]
  apply integral_mono_of_nonneg (ae_of_all _ (indicator_nonneg (fun _ _ => sq_nonneg _)))
    ((j.mul_const _).add (ai.integrable_indicator ma))
  filter_upwards [l,current_bound pm a b p r z] with x g d
  simp only [Pi.add_apply]
  have pp := mul_nonneg (mul_nonneg (dist_pos (atPoint w x) V) (pn x)) (flow_pos q L)
  by_cases e : x ∈ ball c (R+h)
  · rw [indicator_of_mem e]
    by_cases u : x ∈ ball c s
    · rw [inr x u,mul_one,indicator_of_notMem (show x ∉ A from fun y => y.2 u),add_zero]
      exact d
    rw [indicator_of_mem (show x ∈ A from ⟨e,u⟩)]
    exact (pow_le_pow_left₀ (norm_nonneg _) g 2).trans (le_add_of_nonneg_left pp)
  rw [indicator_of_notMem e,indicator_of_notMem (show x ∉ A from fun y => e y.1),add_zero]
  exact pp

theorem electric_zero {U : MaxwellGroup.State} {F : Space → Space}
    (mag : ∀ᵐ z, U z = magnetic (F z)) (k : MaxwellGroup.Kernel) (x : Space) :
    readE (k.observe U x) = 0 := by
  rw [Kernel.observe,← readE.integral_comp_comm (k.observe_int U x)]
  apply integral_eq_zero_of_ae
  filter_upwards [mag] with y hy
  rw [hy,map_smul,RelBackground.read_electric,smul_zero]; rfl

theorem electric_sub (k : MaxwellGroup.Kernel) (U V : MaxwellGroup.State) (x : Space) :
    k.observe (U - V) x = k.observe U x - k.observe V x := by
  unfold Kernel.observe
  rw [← integral_sub (k.observe_int U x) (k.observe_int V x)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub U V] with y d
  rw [d,Pi.sub_apply,smul_sub]

theorem electric_weight {U V : MaxwellGroup.State} {F : Space → Space}
    (mag : ∀ᵐ z, V z = magnetic (F z))
    (unit : k.UnitAt h) (c : Space) (s : ℝ)
    (ψ : Space → ℝ) (pn : ∀ x, 0 ≤ ψ x) (pu : ∀ x, ψ x ≤ 1)
    (off : ∀ x, x ∉ ball c s → ψ x = 0) :
    (∫ x, ‖readE (k.observe U x)‖^2 * ψ x) ≤
      ‖localization c (s+h) (U-V)‖^2 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s:=ball c s) (fun y hy => by rw [off y hy,mul_zero])]
  refine le_trans ?_ (observed_local unit (U-V) c s)
  have i : IntegrableOn (fun x => ‖k.observe (U-V) x‖^2) (ball c s) :=
    (((k.observe_smooth _).continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  apply integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (pn x)) i
  filter_upwards with x
  apply (mul_le_of_le_one_right (sq_nonneg _) (pu x)).trans
  have t := readE_bound (k.observe (U-V) x)
  rw [electric_sub,map_sub,electric_zero mag,sub_zero] at t
  simpa only [electric_sub] using pow_le_pow_left₀ (norm_nonneg _) t 2

theorem retarded_bound {a : Space} {R t : ℝ} {U : MaxwellGroup.State}
    (b : WaveZone.Stationary U a R) (ht : 0 ≤ t) {g : ℝ → MaxwellGroup.State}
    (c : IntervalIntegrable g volume 0 t)
    {w : ℝ → ℝ} (m : ContinuousOn w (Icc 0 t))
    (bound : ∀ s ∈ Icc 0 t, ‖localization a (R-s) (g s)‖^2 ≤ w s) :
    ‖localization a (R-t) (forced U g t - U)‖^2 ≤
      (∫ s in (0:ℝ)..t, w s) * t := by
  have le := b.source le_rfl ht c
  have j : IntervalIntegrable (fun s => Real.sqrt (w s)) volume 0 t :=
    m.sqrt.intervalIntegrable_of_Icc ht
  have v := le.trans (intervalIntegral.integral_mono_on ht (localized_int a R c) j
    (fun s hs => Real.le_sqrt_of_sq_le (bound s hs)))
  rw [intervalIntegral.integral_of_le ht] at v ⊢
  apply (pow_le_pow_left₀ (norm_nonneg _) v 2).trans
  have : IsFiniteMeasure (volume.restrict (Ioc 0 t)) := isFiniteMeasure_restrict.mpr
    measure_Ioc_lt_top.ne
  have ml : MemLp (fun s => Real.sqrt (w s)) 2 (volume.restrict (Ioc 0 t)) := by
    apply (memLp_two_iff_integrable_sq ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp j).aestronglyMeasurable).mpr
    exact (m.sqrt.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have z := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq ml (memLp_const (1:ℝ))
  simp only [mul_one,one_pow,setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le ht,
    sub_zero] at z
  refine z.trans_eq (congrArg (· * t) (integral_congr_ae ?_))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact Real.sq_sqrt ((sq_nonneg _).trans (bound s (Ioc_subset_Icc_self hs)))
