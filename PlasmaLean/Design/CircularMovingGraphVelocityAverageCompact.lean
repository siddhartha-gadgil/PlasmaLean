/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphVelocityAverageStream
public import Mathlib.Analysis.Fourier.LpSpace

/-! # Compactness for localized momentum averages -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Average
open Metric
open scoped ENNReal

open scoped ContDiff Topology

open Filter Topology

open FourierTransform
open scoped SchwartzMap

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped FourierTransform



private theorem waveInt {g : E → ℂ} (i : Integrable g) (x : E) :
    Integrable (fun y => 𝐞 (-⟪y,x⟫) • g y) := by
  have h : Continuous (fun y => 𝐞 (-⟪y,x⟫)) := continuous_fourierChar.comp (by fun_prop)
  refine i.norm.mono' (h.aestronglyMeasurable.smul i.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun y => by simp [Circle.smul_def]

theorem waveCompact {g : ℕ → E → ℂ} (i : ∀ n, Integrable (g n))
    {B : ℝ} (bd : ∀ n, (∫ x, ‖g n x‖) ≤ B)
    {K : Set E} (cp : IsCompact K) (loc : ∀ n, ∀ᵐ x ∂volume, x ∉ K → g n x = 0) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ x, CauchySeq (fun n => 𝓕 (g (r n)) x) := by
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq E
  have image : ∀ n, (fun j => 𝓕 (g n) (d j)) ∈
      {f : ℕ → ℂ | ∀ j, f j ∈ closedBall (0 : ℂ) B} := by
    intro n j
    rw [mem_closedBall,dist_zero_right]
    exact (norm_fourier_le_integral_norm _ _).trans (bd n)
  obtain ⟨a,_,r,hr,t⟩ :=
    (isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)).tendsto_subseq image
  have : CompactSpace K := isCompact_iff_compactSpace.mp cp
  let wave : E → C(K,ℂ) := fun x => ⟨fun y => (𝐞 (-⟪y.val,x⟫) : ℂ),
    continuous_subtypeVal.comp (continuous_fourierChar.comp (by fun_prop))⟩
  have cw : Continuous wave := ContinuousMap.continuous_of_continuous_uncurry wave
    (continuous_subtypeVal.comp (continuous_fourierChar.comp
      (show Continuous (fun z : E × K => -⟪z.2.val,z.1⟫) by fun_prop)))
  have a' : ∀ n x y, dist (𝓕 (g n) x) (𝓕 (g n) y) ≤ dist (wave x) (wave y) * B := by
    intro n x y
    rw [dist_eq_norm,Real.fourier_eq,Real.fourier_eq,
      ← integral_sub (waveInt (i n) x) (waveInt (i n) y)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (bd n) dist_nonneg)
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
      ((waveInt (i n) x).sub (waveInt (i n) y)).norm ((i n).norm.const_mul _) ?_)
    filter_upwards [loc n] with z hz
    by_cases h : z ∈ K
    · simp only [Circle.smul_def,← sub_smul,norm_smul]
      have j := ContinuousMap.dist_apply_le_dist (f := wave x) (g := wave y) ⟨z,h⟩
      rw [dist_eq_norm] at j
      exact mul_le_mul_of_nonneg_right j (norm_nonneg _)
    · simp [hz h]
  refine ⟨r,hr,fun x => Metric.cauchySeq_iff.mpr ?_⟩
  intro ε pe
  have tr : Tendsto (fun y => dist (wave x) (wave y) * B) (𝓝 x) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := wave x)).dist (cw.tendsto x)).mul_const B
  obtain ⟨δ,pδ,hδ⟩ := Metric.eventually_nhds_iff.mp (tr.eventually (gt_mem_nhds (by
    exact div_pos pe (by norm_num : (0:ℝ) < 3))))
  obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp hd x δ pδ
  have q : ∀ n, dist (𝓕 (g n) x) (𝓕 (g n) (d j)) < ε/3 := fun n =>
    (a' n x _).trans_lt (hδ (by rwa [dist_comm]))
  obtain ⟨N,u⟩ := Metric.cauchySeq_iff.mp (tendsto_pi_nhds.mp t j).cauchySeq (ε/3) (by positivity)
  refine ⟨N,fun j' pj k pk => ?_⟩
  have v : dist (𝓕 (g (r j')) (d j)) (𝓕 (g (r k)) (d j)) < ε/3 := u j' pj k pk
  exact (dist_triangle4 _ _ _ _).trans_lt (lt_of_lt_of_eq
    (add_lt_add (add_lt_add (q (r j')) v) (by rw [dist_comm]; exact q (r k))) (by ring))

private theorem dist_sq {g h : E → ℂ} (l : MemLp g 2) (r : MemLp h 2)
    (i : Integrable g) (j : Integrable h) :
    dist (l.toLp g) (r.toLp h) ^2 = ∫ x, ‖𝓕 g x - 𝓕 h x‖^2 := by
  rw [dist_eq_norm,← Lp.norm_fourier_eq,FourierTransform.fourier_sub]
  let a := 𝓕 (l.toLp g) - 𝓕 (r.toLp h)
  change ‖a‖^2 = _
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (𝓕 (l.toLp g)) (𝓕 (r.toLp h)),fourier_ae i l,
    fourier_ae j r] with x u v w
  change ⟪a x,a x⟫ = _
  rw [real_inner_self_eq_norm_sq]
  unfold a
  rw [u,Pi.sub_apply,v,w]

/-- L² precompactness for localized densities from uniform spectral tightness. -/
theorem compact_of_tail {g : ℕ → E → ℂ} (i : ∀ n, Integrable (g n))
    (l : ∀ n, MemLp (g n) 2)
    {B : ℝ} (bd : ∀ n, (∫ x, ‖g n x‖) ≤ B)
    {K : Set E} (cp : IsCompact K) (loc : ∀ n, ∀ᵐ x ∂volume, x ∉ K → g n x = 0)
    (small : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ n,
      (∫ x in (closedBall (0 : E) R)ᶜ, ‖𝓕 (g n) x‖^2) < ε) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ u : Lp ℂ 2 (volume : Measure E),
      Tendsto (fun n => (l (r n)).toLp (g (r n))) atTop (𝓝 u) := by
  obtain ⟨r,hr,t⟩ := waveCompact i bd cp loc
  refine ⟨r,hr,cauchySeq_tendsto_of_complete ?_⟩
  by_contra nh
  rw [Metric.cauchySeq_iff] at nh
  push Not at nh
  obtain ⟨ε,pe,bad⟩ := nh
  choose a ha v hv gap using bad
  obtain ⟨R,hR⟩ := small (ε^2/8) (by positivity)
  let D := closedBall (0 : E) R
  have fin : IsFiniteMeasure (volume.restrict D) := ⟨by simp [D,measure_closedBall_lt_top]⟩
  let F := fun n => 𝓕 (g n)
  have m : ∀ n, MemLp (F n) 2 := fun n =>
    (Lp.memLp _).ae_eq (fourier_ae (i n) (l n))
  have sq : ∀ n, Integrable (fun x => ‖F n x‖^2) := fun n =>
    (memLp_two_iff_integrable_sq_norm (m n).aestronglyMeasurable).mp (m n)
  have ds : ∀ j k, Integrable (fun x => ‖F j x - F k x‖^2) := fun j k =>
    (memLp_two_iff_integrable_sq_norm ((m j).sub (m k)).aestronglyMeasurable).mp ((m j).sub (m k))
  have low : Tendsto (fun n => ∫ x in D, ‖F (r (a n)) x - F (r (v n)) x‖^2) atTop (𝓝 0) := by
    rw [← integral_zero E ℝ (μ := volume.restrict D)]
    refine tendsto_integral_of_dominated_convergence (fun _ => (B+B)^2)
      (fun n => (ds _ _).aestronglyMeasurable.restrict) (integrable_const _) ?_ ?_
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs,abs_pow,abs_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (add_le_add
        ((norm_fourier_le_integral_norm _ _).trans (bd _))
        ((norm_fourier_le_integral_norm _ _).trans (bd _)))) _
    · refine Eventually.of_forall fun x => ?_
      obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (t x)
      have u := (hz.comp (tendsto_atTop_mono ha tendsto_id)).sub
        (hz.comp (tendsto_atTop_mono hv tendsto_id))
      simpa [F,Function.comp] using u.norm.pow 2
  obtain ⟨n,hn⟩ := (low.eventually (gt_mem_nhds (by positivity : 0 < ε^2 / 2))).exists
  let j := r (a n)
  let k := r (v n)
  have high : (∫ x in Dᶜ, ‖F j x - F k x‖^2) ≤
      2 * ((∫ x in Dᶜ, ‖F j x‖^2) + (∫ x in Dᶜ, ‖F k x‖^2)) := by
    rw [← integral_add (sq j).integrableOn (sq k).integrableOn,← integral_const_mul]
    refine integral_mono (ds j k).integrableOn (((sq j).add (sq k)).integrableOn.const_mul _)
      (fun x => ?_)
    change ‖F j x - F k x‖^2 ≤ 2 * (‖F j x‖^2 + ‖F k x‖^2)
    nlinarith [norm_sub_le (F j x) (F k x),norm_nonneg (F j x-F k x),
      sq_nonneg (‖F j x‖-‖F k x‖)]
  have q := pow_le_pow_left₀ pe.le (gap n) 2
  rw [dist_sq _ _ (i j) (i k),← integral_add_compl measurableSet_closedBall (ds j k)] at q
  linarith only [q,high,hn,hR j,hR k]

/-- Subsequential strong compactness of velocity averages from a common compact
space-time support, uniform L¹ and L² budgets and the weak streaming law. -/
theorem compact {P m H : ℝ} {φ : Space → ℝ} {τ : E → ℝ} {k : E → Space}
    {ι : Type} [Fintype ι]
    (c : ContDiff ℝ ∞ φ) (hm : 0 < m)
    (freq : ∀ x, ‖x‖ ≤ |τ x| + ‖k x‖)
    {u : ℕ → E × Space → ℂ} {a : ℕ → ι → E × Space → ℂ}
    {D : ℕ → ι → (Space → ℝ) → Space → ℝ}
    (meas : ∀ n, Measurable (u n))
    (i : ∀ n, Integrable (u n) (volume.prod (ν P)))
    (l : ∀ n, MemLp (u n) 2 (volume.prod (ν P)))
    (str : ∀ n, Stream m P H τ k φ (u n) (a n) (D n))
    {M B : ℝ} (bd : ∀ n, (∫ w, ‖u n w‖^2 ∂volume.prod (ν P)) +
      factor ι P H * (∑ j, ∫ w, ‖a n j w‖^2 ∂volume.prod (ν P)) ≤ M)
    (dom : ∀ n, (∫ w, ‖u n w‖ ∂volume.prod (ν P)) ≤ B)
    {K : Set E} (cp : IsCompact K)
    (loc : ∀ n, ∀ᵐ w ∂volume.prod (ν P), w.1 ∉ K → u n w = 0) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ g : Lp ℂ 2 (volume : Measure E),
      Tendsto (fun n => ∫ x, ‖observe P φ (u (r n)) x - g x‖^2) atTop (𝓝 0) := by
  obtain ⟨C,b⟩ := (isCompact_closedBall (0 : Space) P).exists_bound_of_continuousOn
    c.continuous.continuousOn
  have d := fun n => observe_bound (meas n) c.continuous b (i n) (l n)
  have j : ∀ n, (∫ x, ‖observe P φ (u n) x‖) ≤ |C| * B := fun n =>
    (d n).2.2.trans (mul_le_mul (le_abs_self _) (dom n) (integral_nonneg fun _ => norm_nonneg _)
      (abs_nonneg _))
  have sup : ∀ n, ∀ᵐ x ∂volume, x ∉ K → observe P φ (u n) x = 0 := by
    intro n
    filter_upwards [Measure.ae_ae_of_ae_prod (loc n)] with x hx
    intro off
    exact integral_eq_zero_of_ae (hx.mono fun p hp => by simp [hp off])
  have tight : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ n,
      (∫ x in (closedBall (0 : E) R)ᶜ, ‖𝓕 (observe P φ (u n)) x‖^2) < ε := by
    obtain ⟨C',pC,h⟩ := tail (μ := (volume : Measure E)) c hm P
    intro ε pe
    have t : Tendsto (fun η : ℝ => C'*η*M) (𝓝[>] 0) (𝓝 0) := by
      have t : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (t.const_mul C').mul_const M
    have y : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η ∧ η < 1/2 ∧ C'*η*M < ε := by
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds,
        t.eventually (gt_mem_nhds pe)] with x a b d
      exact ⟨a,b,d⟩
    obtain ⟨η,he,le,hs⟩ := y.exists
    refine ⟨(η^4)⁻¹,fun n => ?_⟩
    have e := spectrum_energy (meas n) (i n) (l n)
    have z := (str n).size
    have zs : Integrable (fun x => (sourceSize P H (a n) x)^2) := by
      simpa [Real.norm_eq_abs] using (memLp_two_iff_integrable_sq_norm
        z.1.aestronglyMeasurable).mp z.1
    refine lt_of_le_of_lt (h (f := spectrum (u n)) (A := sourceSize P H (a n))
      he le.le freq ?_ (e.2.1.add zs)) ?_
    · filter_upwards [e.1,(str n).source hm (i n)] with x hx hy
      exact ⟨commute c.continuous (i n) x,hx,hy⟩
    · unfold cost
      rw [integral_add e.2.1 zs,e.2.2,z.2]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (bd n) (by positivity)) hs
  obtain ⟨r,hr,g,lim⟩ := compact_of_tail (fun n => (d n).1) (fun n => (d n).2.1) j cp sup tight
  refine ⟨r,hr,g,?_⟩
  have t := (lim.sub (tendsto_const_nhds (x := g))).norm.pow 2
  simp only [sub_self,norm_zero,zero_pow (by norm_num : 2 ≠ 0)] at t
  refine t.congr fun n => ?_
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub ((d (r n)).2.1.toLp _) g,(d (r n)).2.1.coeFn_toLp] with x h₁ h₂
  simp only [real_inner_self_eq_norm_sq,h₁,Pi.sub_apply,h₂]
