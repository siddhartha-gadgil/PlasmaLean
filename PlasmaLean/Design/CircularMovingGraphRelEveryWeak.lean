/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedWhole
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumWeak
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-! # Recovering all temporal slices of a bounded phase density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

namespace Every


variable {S : ℝ} {h : Phase → ℝ} {B : Weight → ℝ → ℝ}

/-- Representative at one instant, with the two ceilings folded into h. -/
structure Slice (h : Phase → ℝ) (B : Weight → ℝ → ℝ) (t : ℝ) (f : Phase → ℝ) : Prop where
  meas : Measurable f
  bound : ∀ᵐ x ∂ν, f x ∈ Icc 0 (h x)
  test : ∀ φ, Test φ → (∀ i, ContDiff ℝ 2 (φ i)) →
    (∫ x, f x * eval φ t x ∂ν) = B φ t

theorem slices (ps : 0 < S) (ih : Integrable h ν) (sh : MemLp h 2 ν)
    (cb : ∀ φ, Test φ → (∀ i, ContDiff ℝ 2 (φ i)) → ContinuousOn (B φ) (Icc 0 S))
    (ae : ∀ᵐ t ∂volume.restrict (Ioc 0 S), ∃ f, Slice h B t f)
    {t : ℝ} (ht : t ∈ Icc 0 S) : ∃ f, Slice h B t f := by
  classical
  let D := {s | s ∈ Ioc 0 S → ∃ f, Slice h B s f}
  have d : Dense D := Measure.dense_of_ae ((ae_restrict_iff' measurableSet_Ioc).mp ae)
  have cl : t ∈ closure (Ioo 0 S ∩ D) := by
    have l : t ∈ closure (Ioo 0 S) := by rw [closure_Ioo ps.ne]; exact ht
    refine closure_minimal (s:=Ioo 0 S) ?_ isClosed_closure l
    intro x hx
    rw [_root_.mem_closure_iff]
    intro U op u
    obtain ⟨y,⟨j,m⟩,k⟩ := d.inter_open_nonempty _ (op.inter isOpen_Ioo) ⟨x,u,hx⟩
    exact ⟨y,j,m,k⟩
  obtain ⟨a,ha,lim⟩ := mem_closure_iff_seq_limit.mp cl
  choose g ag using fun n => (ha n).2 (Ioo_subset_Ioc_self (ha n).1)
  have sg (n) : MemLp (g n) 2 ν := sh.mono' (ag n).meas.aestronglyMeasurable
    ((ag n).bound.mono fun _ j => (Real.norm_of_nonneg j.1).trans_le j.2)
  have le (n) : (sg n).toLp _ ∈ Icc 0 (sh.toLp _) := by
    rw [mem_Icc,← Lp.coeFn_nonneg,← Lp.coeFn_le]
    constructor
    all_goals
      filter_upwards [(sg n).coeFn_toLp,sh.coeFn_toLp,(ag n).bound] with x eq ex b
      first | exact b.1.trans_eq eq.symm | exact eq.trans_le (b.2.trans_eq ex.symm)
  obtain ⟨z,hz,u,hu,tend⟩ := weak_interval _ _ le
  refine ⟨u,(Lp.stronglyMeasurable u).measurable,?_,?_⟩
  · filter_upwards [(Lp.coeFn_nonneg _).mpr hu.1,(Lp.coeFn_le _ _).mpr hu.2,
      sh.coeFn_toLp] with x e l j
    exact ⟨e,l.trans_eq j⟩
  intro φ τ c
  obtain ⟨M,m⟩ := τ.bound
  have bound (s x) : ‖eval φ s x‖ ≤ |M| := by
    simpa only [Complex.norm_real] using (m s x).trans (le_abs_self M)
  have se : MemLp (eval φ t) 2 ν := by
    obtain ⟨R,d⟩ := (isCompact_iUnion fun i => (τ.supp i).isCompact).isBounded.subset_closedBall 0
    let K := closedBall (0:Space) R ×ˢ allSlots R
    have k : MeasurableSet K := measurableSet_closedBall.prod (MeasurableSet.univ.prod measurableSet_closedBall)
    have mK : ν K ≠ ⊤ := by
      rw [show ν = volume.prod Species.μ from rfl,Measure.prod_prod]
      exact ENNReal.mul_ne_top (measure_closedBall_lt_top.ne) (allSlots_finite R)
    refine ((memLp_indicator_iff_restrict k.nullMeasurableSet).mpr
      (show MemLp (fun _ => |M|) 2 (ν.restrict K) from by
        have : IsFiniteMeasure (ν.restrict K) := ⟨by simpa [k] using mK.lt_top⟩
        exact memLp_const _)).mono' (τ.eval_cont t).measurable.aestronglyMeasurable ?_
    filter_upwards with x
    by_cases j : x ∈ K
    · rw [indicator_of_mem j]
      exact bound t x
    have z0 : (t,x.1,x.2.2) ∉ tsupport (φ x.2.1) := by
      intro a
      have r := d (mem_iUnion.mpr ⟨_,a⟩)
      rw [mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def] at r
      obtain ⟨l,h⟩ := max_le_iff.mp (max_le_iff.mp r).2
      exact j ⟨mem_closedBall_zero_iff.mpr l,mem_univ _,mem_closedBall_zero_iff.mpr h⟩
    rw [eval,image_eq_zero_of_notMem_tsupport z0,norm_zero,indicator_of_notMem j]
  have l : Tendsto (fun n => ∫ x, g (z n) x * eval φ t x ∂ν) atTop
      (𝓝 (∫ x, u x * eval φ t x ∂ν)) := by
    have p := tend (se.toLp _)
    have eq (v : Lp ℝ 2 ν) (w : Phase → ℝ) (h : ⇑v =ᵐ[ν] w) :
        ⟪se.toLp _,v⟫ = ∫ x, w x * eval φ t x ∂ν := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [se.coeFn_toLp,h] with x b e
      simp [b,e]
    simp_rw [fun n => eq _ _ (sg n).coeFn_toLp,eq u _ EventuallyEq.rfl] at p
    exact p
  have lm := lim.comp hz.tendsto_atTop
  have b := (cb φ τ c t ht).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨lm,Eventually.of_forall fun n => Ioo_subset_Icc_self (ha (z n)).1⟩)
  have ig (n) : Integrable (g (z n)) ν := ih.mono' (ag _).meas.aestronglyMeasurable
    ((ag _).bound.mono fun _ j => (Real.norm_of_nonneg j.1).trans_le j.2)
  have i (s n) : Integrable (fun x => g (z n) x * eval φ s x) ν :=
    (ig n).mul_bdd (τ.eval_cont s).measurable.aestronglyMeasurable
      (ae_of_all _ (bound s))
  have e : Tendsto (fun n => (∫ x, g (z n) x * eval φ t x ∂ν) - B φ (a (z n))) atTop (𝓝 0) := by
    simp_rw [← fun n => (ag (z n)).test φ τ c,← fun n => integral_sub (i t n) (i (a (z n)) n)]
    rw [← integral_zero Phase ℝ (μ:=ν)]
    refine tendsto_integral_of_dominated_convergence (fun x => h x * (|M|+|M|))
      (fun n => ((i t n).sub (i (a (z n)) n)).aestronglyMeasurable)
      (ih.mul_const _) ?_ ?_
    · intro n
      filter_upwards [(ag (z n)).bound] with x j
      rw [← mul_sub,norm_mul,Real.norm_of_nonneg j.1]
      exact mul_le_mul j.2 ((norm_sub_le ..).trans (add_le_add (bound t x) (bound _ x)))
        (norm_nonneg _) (j.1.trans j.2)
    filter_upwards [ae_all_iff.mpr fun n => (ag (z n)).bound] with x j
    simp_rw [← mul_sub]
    have p := ((τ.cont x.2.1).comp (continuous_id.prodMk
      (continuous_const (y:=(x.1,x.2.2))))).continuousAt.tendsto.comp lm
    exact squeeze_zero_norm (fun n => (norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_right ((Real.norm_of_nonneg (j n).1).trans_le (j n).2)
        (norm_nonneg _))) (by simpa [eval] using
          (tendsto_const_nhds (x:=h x)).mul (((tendsto_const_nhds (x:=eval φ t x)).sub p).norm))
  exact sub_eq_zero.mp (tendsto_nhds_unique (l.sub b) e)

end Every

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
