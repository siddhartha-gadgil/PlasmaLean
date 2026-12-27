/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierCut

/-! # From decreasing terminal tests to almost-everywhere bounds -/
@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Multiplier
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff
variable {T R K : ℝ} {B : ℝ → ℝ}

def TestBound (T K R : ℝ) (B : ℝ → ℝ) : Prop :=
  ∀ ψ, Terminal T ψ → (∀ t ∈ Icc 0 T, deriv ψ t ≤ 0) →
    (∫ t in Ioc 0 T, (-deriv ψ t)*B t) ≤ R + K * ∫ t in Ioc 0 T, ψ t * B t

private theorem backward {h : ℝ → ℝ} (pt : 0 < T) (k : 0 ≤ K)
    (c : ContDiff ℝ ∞ h) (p : ∀ t, 0 ≤ h t) {D : ℝ}
    (a : exp (K*T) * (∫ s in Ioc 0 T, h s) ≤ D) (b : 0 < D) :
    ∃ ψ, Terminal T ψ ∧ (∀ t ∈ Icc 0 T, deriv ψ t ≤ 0) ∧
      ∀ t, -deriv ψ t = K*ψ t + h t/D := by
  let f := fun t => exp (K*t)*h t
  let H := fun t => ∫ s in t..T, f s
  have cf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have j (t : ℝ) : HasDerivAt H (-f t) t :=
    intervalIntegral.integral_hasDerivAt_left (cf.continuous.intervalIntegrable _ _)
      cf.continuous.stronglyMeasurable.stronglyMeasurableAtFilter cf.continuous.continuousAt
  have m : ContDiff ℝ ∞ H := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (j t).differentiableAt,?_⟩
    rw [show deriv H = -f from funext fun t => (j t).deriv]
    exact cf.neg
  let ψ := fun t => exp (-(K*t)) * H t / D
  have e (t : ℝ) : -deriv ψ t = K*ψ t + h t/D := by
    have q := (((((hasDerivAt_id' t).const_mul K).neg.exp).mul (j t)).div_const D).deriv
    unfold ψ
    simp only [Pi.mul_apply,Pi.neg_apply] at q
    rw [q,exp_neg]
    unfold f
    field_simp
    ring
  have g (t : ℝ) (ht : t ∈ Icc 0 T) : ψ t ∈ Icc (0:ℝ) 1 := by
    have l : 0 ≤ H t := intervalIntegral.integral_nonneg ht.2
      (fun x _ => mul_nonneg (exp_pos _).le (p x))
    refine ⟨div_nonneg (mul_nonneg (exp_pos _).le l) b.le,(div_le_one b).mpr ?_⟩
    apply (mul_le_of_le_one_left l (exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg k ht.1)))).trans
    refine (intervalIntegral.integral_mono_interval ht.1 ht.2 le_rfl
      (ae_of_all _ fun x => mul_nonneg (exp_pos _).le (p x))
      (cf.continuous.intervalIntegrable _ _)).trans ?_
    rw [intervalIntegral.integral_of_le pt.le]
    apply le_trans _ a
    rw [← integral_const_mul]
    apply setIntegral_mono_on (cf.continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (c.continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self |>.const_mul _) measurableSet_Ioc
    exact fun x hx => mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hx.2 k)) (p x)
  refine ⟨ψ,⟨by unfold ψ; fun_prop,g,by simp [ψ,H]⟩,fun t ht => ?_,e⟩
  have u := add_nonneg (mul_nonneg k (g t ht).1) (div_nonneg (p t) b.le)
  rwa [← e,neg_nonneg] at u

private theorem tested (pt : 0 < T) (k : 0 ≤ K) (ib : IntegrableOn B (Ioc 0 T))
    (w : TestBound T K R B) {h : ℝ → ℝ} (c : ContDiff ℝ ∞ h) (p : ∀ t, 0 ≤ h t) :
    0 ≤ ∫ t in Ioc 0 T, h t * (exp (K*T)*R - B t) := by
  have i {f : ℝ → ℝ} (cf : Continuous f) :
      IntegrableOn (fun t => f t * B t) (Ioc 0 T) :=
    (IntegrableOn.continuousOn_mul cf.continuousOn
      ((integrableOn_Icc_iff_integrableOn_Ioc).mpr ib) isCompact_Icc).mono_set Ioc_subset_Icc_self
  let N := exp (K*T) * (∫ s in Ioc 0 T, h s)
  have m : 0 ≤ N := mul_nonneg (exp_pos _).le (integral_nonneg p)
  have l : (∫ t in Ioc 0 T, h t * B t) ≤ N * R := by
    have tend : Tendsto (fun δ : ℝ => (N+δ)*R) (𝓝[>] 0) (𝓝 (N*R)) := by
      simpa using (show Continuous (fun δ : ℝ => (N+δ)*R) by fun_prop).continuousWithinAt
        (x:=0) (s:=Ioi 0) |>.tendsto
    apply ge_of_tendsto tend
    filter_upwards [self_mem_nhdsWithin] with δ hd
    have u : 0 < δ := hd
    have b := add_pos_of_nonneg_of_pos m u
    obtain ⟨ψ,j,g,e⟩ := backward pt k c p (le_add_of_nonneg_right u.le) b
    have y := w ψ j g
    have z (t : ℝ) : -deriv ψ t * B t =
        K*(ψ t * B t) + (h t*B t)/(N+δ) := by rw [e]; ring
    simp_rw [z] at y
    rw [integral_add ((i j.smooth.continuous).const_mul K) ((i c.continuous).div_const _),
      integral_const_mul,integral_div] at y
    rw [mul_comm,← div_le_iff₀ b]
    linarith
  simp_rw [mul_sub]
  rw [integral_sub ((c.continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mul_const _)
    (i c.continuous),integral_mul_const,sub_nonneg]
  exact l.trans_eq (by unfold N; ring)

private theorem on_open {μ : Measure ℝ} {f : ℝ → ℝ} (i : Integrable f μ)
    (w : ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → (∀ t, 0 ≤ h t) → 0 ≤ ∫ t, h t*f t ∂μ)
    (a b : ℝ) : 0 ≤ ∫ t in Ioo a b, f t ∂μ := by
  let g := fun (n : ℕ) (t : ℝ) =>
    smoothTransition (n*(t-a)) * smoothTransition (n*(b-t))
  have c (n : ℕ) : ContDiff ℝ ∞ (g n) :=
    (smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t => (n:ℝ)*(t-a)))).mul
      (smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t => (n:ℝ)*(b-t))))
  have p (n : ℕ) (t : ℝ) : 0 ≤ g n t :=
    mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
  rw [← integral_indicator measurableSet_Ioo]
  refine ge_of_tendsto (tendsto_integral_of_dominated_convergence
    (F:=fun n t => g n t * f t) (fun t => ‖f t‖)
    (fun n => (c n).continuous.aestronglyMeasurable.mul i.aestronglyMeasurable)
    i.norm ?_ ?_) (Eventually.of_forall fun n => w _ (c n) (p n))
  · intro n
    filter_upwards with t
    rw [norm_mul,Real.norm_of_nonneg (p n t)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_left (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
        (smoothTransition.le_one _))
  filter_upwards with t
  apply tendsto_const_nhds.congr'
  by_cases ht : t ∈ Ioo a b
  · have l := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (1/(t-a)))
    have r := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (1/(b-t)))
    filter_upwards [l,r] with n u v
    simp [g,ht,smoothTransition.one_of_one_le ((div_le_iff₀ (sub_pos.mpr ht.1)).mp u),
      smoothTransition.one_of_one_le ((div_le_iff₀ (sub_pos.mpr ht.2)).mp v)]
  filter_upwards with n
  rw [indicator_of_notMem ht]
  simp only [mem_Ioo,not_and_or,not_lt] at ht
  rcases ht with h|h
  · simp [g,smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (sub_nonpos.mpr h))]
  simp [g,smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (sub_nonpos.mpr h))]

/-- The test inequality already gives a one-sided bound for signed integrable data.
Normalization by a positive slack permits test functions of zero mass. -/
theorem TestBound.ae_le (w : TestBound T K R B) (pt : 0 < T) (k : 0 ≤ K)
    (ib : IntegrableOn B (Ioc 0 T)) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), B t ≤ exp (K*T)*R := by
  let f := fun t => exp (K*T)*R-B t
  have i : IntegrableOn f (Ioc 0 T) :=
    (integrableOn_const (measure_Ioc_lt_top (μ:=volume)).ne).sub ib
  have s : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le pt.le).mpr i
  let F := fun x => ∫ t in (0:ℝ)..x, f t
  have m : MonotoneOn F (Icc 0 T) := by
    intro a ha b hb h
    have g := on_open i (fun _ c p => tested pt k ib w c p) a b
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ:=volume.restrict (Ioc 0 T))),
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc ha.1 hb.2)] at g
    have u (x) (hx : x ∈ Icc 0 T) : IntervalIntegrable f volume 0 x :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mpr
        (i.mono_set (Ioc_subset_Ioc le_rfl hx.2))
    unfold F
    rw [← sub_nonneg,intervalIntegral.integral_interval_sub_left (u _ hb) (u _ ha),
      intervalIntegral.integral_of_le h]
    exact g
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ:=volume))]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae
    s.ae_hasDerivAt_integral] with t ht j
  have e : HasDerivAt F (f t) t :=
    j (by rw [uIcc_of_le pt.le]; exact Ioo_subset_Icc_self ht) _ left_mem_uIcc
  have a := m.derivWithin_nonneg (x:=t)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),e.deriv] at a
  exact sub_nonneg.mp a

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Multiplier
