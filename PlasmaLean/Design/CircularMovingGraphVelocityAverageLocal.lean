/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphVelocityAverageWeak
public import PlasmaLean.Design.CircularMovingGraphAngularStep

/-! # Interior localization of the kinetic equation -/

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



variable {P : ℝ} {φ : Space → ℝ} {v : Space → E}
  {f : E × Space → ℂ} {a : Channel → E × Space → ℂ} {ρ : ℝ → ℝ} {h : ℝ}
  {χ : E → ℂ}

/-- Space-time localized kinetic equation on the support of a cutoff. -/
def InteriorLaw (U : Set E) (P : ℝ) (φ : Space → ℝ) (v : Space → E)
    (f : E × Space → ℂ) (a : Channel → E × Space → ℂ) (ρ : ℝ → ℝ) (h : ℝ) :=
  ∀ b : E → ℂ, ContDiff ℝ ∞ b → HasCompactSupport b → tsupport b ⊆ U →
    ∀ ψ : Space → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ tsupport φ →
    (∫ w, fderiv ℝ b w.1 (v w.2) * (ψ w.2 • f w) ∂volume.prod (ν P)) =
      ∑ j, ∫ w, b w.1 * (tests ρ h j ψ w.2 • a j w) ∂volume.prod (ν P)

def localize (χ : E → ℂ) (f : E × Space → ℂ) (w : E × Space) := χ w.1 * f w

/-- The signed scalar source gains the commutator with the streaming derivative. -/
def sources (χ : E → ℂ) (v : Space → E) (f : E × Space → ℂ)
    (a : Channel → E × Space → ℂ) (j : Channel) (w : E × Space) :=
  match j with
  | none => χ w.1 * a none w - fderiv ℝ χ w.1 (v w.2) * f w
  | some i => χ w.1 * a (some i) w

abbrev box (χ : E → ℂ) (P : ℝ) := tsupport χ ×ˢ closedBall (0 : Space) P

private theorem weighted {G : E × Space → ℂ} (c : Continuous G)
    (k : HasCompactSupport χ) (off : ∀ w : E × Space, w.1 ∉ tsupport χ → G w = 0)
    (i : IntegrableOn f (box χ P) (volume.prod (ν P))) :
    Integrable (fun w => G w * f w) (volume.prod (ν P)) := by
  have cp : IsCompact (box χ P) := k.prod (isCompact_closedBall _ _)
  have o := (i.continuousOn_smul c.continuousOn cp).integrable_indicator cp.measurableSet
  refine o.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem
    (μ := volume) (s := closedBall (0 : Space) P) measurableSet_closedBall)] with w hw
  by_cases b : w.1 ∈ tsupport χ
  · rw [indicator_of_mem (show w ∈ box χ P from ⟨b,hw⟩)]
    rfl
  · rw [indicator_of_notMem (show w ∉ box χ P from fun hy => b hy.1),off w b,zero_mul]

theorem InteriorLaw.localize {U : Set E} (e : InteriorLaw U P φ v f a ρ h)
    (cv : Continuous v) (c : ContDiff ℝ ∞ χ) (k : HasCompactSupport χ)
    (sub : tsupport χ ⊆ U)
    (i : IntegrableOn f (box χ P) (volume.prod (ν P)))
    (j : IntegrableOn (a none) (box χ P) (volume.prod (ν P))) :
    WeakLaw P φ v (Average.localize χ f) (sources χ v f a) (tests ρ h) := by
  intro b cb _kb ψ cp sp
  have t := e (χ*b) (c.mul cb) k.mul_right (tsupport_mul_subset_left.trans sub) ψ cp sp
  let F := fun w : E × Space => fderiv ℝ b w.1 (v w.2) * (ψ w.2 • Average.localize χ f w)
  let G := fun w : E × Space => b w.1 * (ψ w.2 • (fderiv ℝ χ w.1 (v w.2) * f w))
  let A := fun w : E × Space => b w.1 * (ψ w.2 • (χ w.1 * a none w))
  have cf := c.continuous_fderiv (by simp)
  have bf := cb.continuous_fderiv (by simp)
  have fi : Integrable F (volume.prod (ν P)) := by
    have y := weighted (G := fun w => fderiv ℝ b w.1 (v w.2) * (ψ w.2 : ℂ) * χ w.1)
      (by have := c.continuous; have := cp.continuous; fun_prop) k
      (fun w h => by simp [image_eq_zero_of_notMem_tsupport h]) i
    simpa only [F,Average.localize,mul_assoc,Complex.real_smul] using y
  have gi : Integrable G (volume.prod (ν P)) := by
    have y := weighted (G := fun w => b w.1 * (ψ w.2 : ℂ) * fderiv ℝ χ w.1 (v w.2))
      (by have := cb.continuous; have := cp.continuous; fun_prop) k
      (fun w h => by simp [fderiv_of_notMem_tsupport ℝ h]) i
    simpa only [G,mul_assoc,Complex.real_smul] using y
  have ai : Integrable A (volume.prod (ν P)) := by
    have y := weighted (G := fun w => b w.1 * (ψ w.2 : ℂ) * χ w.1)
      (by have := cb.continuous; have := c.continuous; have := cp.continuous; fun_prop) k
      (fun w h => by simp [image_eq_zero_of_notMem_tsupport h]) j
    simpa only [A,mul_assoc,Complex.real_smul] using y
  rw [Fintype.sum_option] at t ⊢
  have L : (∫ w, F w ∂volume.prod (ν P)) + (∫ w, G w ∂volume.prod (ν P)) =
      (∫ w, fderiv ℝ (χ*b) w.1 (v w.2) * (ψ w.2 • f w) ∂volume.prod (ν P)) := by
    rw [← integral_add fi gi]
    apply integral_congr_ae
    refine Eventually.of_forall fun w => ?_
    dsimp only
    rw [(((c.differentiable (by simp) w.1).hasFDerivAt).mul
      (cb.differentiable (by simp) w.1).hasFDerivAt).fderiv]
    simp [F,G,Average.localize,Complex.real_smul]
    ring
  rw [← L] at t
  have R : (∫ w, b w.1 * (tests ρ h none ψ w.2 • sources χ v f a none w)
      ∂volume.prod (ν P)) = (∫ w, A w ∂volume.prod (ν P)) - ∫ w, G w ∂volume.prod (ν P) := by
    rw [← integral_sub ai gi]
    simp only [tests,sources,smul_sub,mul_sub,A,G]
  rw [R,sub_add_eq_add_sub]
  refine (eq_sub_of_add_eq t).trans ?_
  congr 1
  apply congrArg₂ (· + ·)
  · apply integral_congr_ae
    refine Eventually.of_forall fun w => ?_
    simp only [tests,A,Complex.real_smul,Pi.mul_apply]
    ring
  · refine Finset.sum_congr rfl fun j _ => integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [sources,Complex.real_smul,Pi.mul_apply]
    ring

/-- Uniform pointwise controls are needed only inside the compact observation cylinder. -/
def BoundedBox (χ : E → ℂ) (P B : ℝ) (f : E × Space → ℂ) :=
  Measurable f ∧ ∀ᵐ w ∂volume.prod (ν P), w ∈ box χ P → ‖f w‖ ≤ B

variable {B : ℝ}
def size (χ : E → ℂ) (P : ℝ) := (volume.prod (ν P)).real (box χ P)

theorem BoundedBox.integrable (b : BoundedBox χ P B f) (k : HasCompactSupport χ) :
    IntegrableOn f (box χ P) (volume.prod (ν P)) := by
  have cp : IsCompact (box χ P) := k.prod (isCompact_closedBall _ _)
  refine ((continuous_const (y := B)).continuousOn.integrableOn_compact
    cp).mono' b.1.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem cp.measurableSet,ae_restrict_of_ae b.2] with w hw h
  exact h hw

theorem BoundedBox.global (b : BoundedBox χ P B f) (k : HasCompactSupport χ)
    (off : ∀ w : E × Space, w.1 ∉ tsupport χ → f w = 0) :
    Integrable f (volume.prod (ν P)) ∧ MemLp f 2 (volume.prod (ν P)) ∧
    (∫ w, ‖f w‖ ∂volume.prod (ν P)) ≤ size χ P * B ∧
    (∫ w, ‖f w‖^2 ∂volume.prod (ν P)) ≤ size χ P * B^2 := by
  have cp : IsCompact (box χ P) := k.prod (isCompact_closedBall _ _)
  have a : ∀ n : ℕ, 0 < n → Integrable (fun w => ‖f w‖ ^ n) (volume.prod (ν P)) ∧
      (∫ w, ‖f w‖^n ∂volume.prod (ν P)) ≤ size χ P * B^n := by
    intro n pn
    have u : ∀ᵐ w ∂volume.prod (ν P), ‖f w‖^n ≤ (box χ P).indicator (fun _ => B^n) w := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem
        measurableSet_closedBall),b.2] with w hw h
      by_cases x : w.1 ∈ tsupport χ
      · have j : w ∈ box χ P := ⟨x,hw⟩
        rw [indicator_of_mem j]
        exact pow_le_pow_left₀ (norm_nonneg _) (h j) _
      · simp [indicator_of_notMem (show w ∉ box χ P from fun hy => x hy.1),off w x,pn.ne']
    have d : Integrable ((box χ P).indicator (fun _ => B^n)) (volume.prod (ν P)) :=
      ((continuous_const (y := B^n)).continuousOn.integrableOn_compact cp).integrable_indicator
        cp.measurableSet
    refine ⟨d.mono' (b.1.norm.pow_const n).aestronglyMeasurable ?_,?_⟩
    · simpa only [Real.norm_eq_abs,abs_pow,abs_norm] using u
    · rw [size,← smul_eq_mul,← setIntegral_const,← integral_indicator cp.measurableSet]
      exact integral_mono_of_nonneg (Eventually.of_forall fun w => by positivity) d u
  have l := a 1 (by norm_num)
  simp only [pow_one] at l
  exact ⟨(integrable_norm_iff b.1.aestronglyMeasurable).mp l.1,
    (memLp_two_iff_integrable_sq_norm b.1.aestronglyMeasurable).mpr (a 2 (by norm_num)).1,
    l.2,(a 2 (by norm_num)).2⟩

/-- Uniform bound for a fixed cutoff; its cost does not depend on the approximation. -/
theorem cutoff_bound (cv : Continuous v) (c : ContDiff ℝ ∞ χ)
    (k : HasCompactSupport χ) (P B : ℝ) (pB : 0 ≤ B) :
    ∃ M : ℝ, ∀ {f : E × Space → ℂ} {a : Channel → E × Space → ℂ},
      BoundedBox χ P B f → (∀ j, BoundedBox χ P B (a j)) →
      BoundedBox χ P M (localize χ f) ∧ ∀ j, BoundedBox χ P M (sources χ v f a j) := by
  have cp : IsCompact (box χ P) := k.prod (isCompact_closedBall _ _)
  have cx := c.continuous.comp (continuous_fst (Y := Space))
  have cd := ((c.continuous_fderiv (by simp)).comp continuous_fst).clm_apply
    (cv.comp continuous_snd)
  obtain ⟨A,ba⟩ := cp.exists_bound_of_continuousOn cx.continuousOn
  obtain ⟨D,bd⟩ := cp.exists_bound_of_continuousOn cd.continuousOn
  refine ⟨|A| * B+|D| * B,?_⟩
  intro f a bf ab
  have u : ∀ {g : E × Space → ℂ}, BoundedBox χ P B g →
      BoundedBox χ P (|A| * B) (localize χ g) := by
    intro g bg
    refine ⟨cx.measurable.mul bg.1,bg.2.mono fun w h hw => ?_⟩
    rw [localize,norm_mul]
    exact mul_le_mul ((ba w hw).trans (le_abs_self _)) (h hw) (norm_nonneg _) (abs_nonneg _)
  have y : ∀ {g : E × Space → ℂ}, BoundedBox χ P B g →
      BoundedBox χ P (|A| * B+|D| * B) (localize χ g) := fun bg =>
    ⟨(u bg).1,(u bg).2.mono fun w h hw => (h hw).trans (le_add_of_nonneg_right (by positivity))⟩
  refine ⟨y bf,?_⟩
  rintro (_|j)
  · refine ⟨(u (ab none)).1.sub (cd.measurable.mul bf.1),?_⟩
    filter_upwards [(u (ab none)).2,bf.2] with w hw hg
    intro p
    exact (norm_sub_le ..).trans (add_le_add (hw p) (by
      rw [norm_mul]
      exact mul_le_mul ((bd w p).trans (le_abs_self _)) (hg p) (norm_nonneg _) (abs_nonneg _)))
  · exact y (ab _)


/-- Interior averaging for a positive mass with singular angular frequency, on any
annulus. Source bounds are local, in unscaled physical spacetime coordinates. -/
theorem interior_compact {m : ℝ} (hm : 0 < m)
    (ct : ContinuousOn ρ (Ioi 0)) (pr : ∀ r > 0, 0 ≤ ρ r) {r : ℝ} (pa : 0 < r)
    (away : ∀ p ∈ tsupport φ, r ≤ ‖p‖) (cf : ContDiff ℝ ∞ φ)
    {τ : E → ℝ} {k : E → Space} (sym : ∀ p x, ⟪v p,x⟫ = symbol m (τ x) (k x) p)
    (freq : ∀ x, ‖x‖ ≤ |τ x| + ‖k x‖)
    (cv : Continuous v) (c : ContDiff ℝ ∞ χ) (kc : HasCompactSupport χ)
    {U : Set E} (sub : tsupport χ ⊆ U)
    {u : ℕ → E × Space → ℂ} {a : ℕ → Channel → E × Space → ℂ} {h : ℕ → ℝ}
    (ph : ∀ n, 0 < h n) (pB : 0 ≤ B)
    (bf : ∀ n, BoundedBox χ P B (u n)) (ab : ∀ n j, BoundedBox χ P B (a n j))
    (law : ∀ n, InteriorLaw U P φ v (u n) (a n) ρ (h n)) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ ∃ g : Lp ℂ 2 (volume : Measure E),
      Tendsto (fun n => ∫ x, ‖χ x * observe P φ (u (z n)) x - g x‖^2) atTop (𝓝 0) := by
  obtain ⟨M,bd⟩ := cutoff_bound cv c kc P B pB
  have bu := fun n => (bd (bf n) (ab n)).1
  have ba := fun n => (bd (bf n) (ab n)).2
  have off : ∀ n, ∀ w : E × Space, w.1 ∉ tsupport χ →
      localize χ (u n) w = 0 ∧ ∀ j, sources χ v (u n) (a n) j w = 0 := by
    intro n w hw
    constructor
    · simp [localize,image_eq_zero_of_notMem_tsupport hw]
    · rintro (_|j) <;> simp [sources,image_eq_zero_of_notMem_tsupport hw,
        fderiv_of_notMem_tsupport ℝ hw]
  have iu := fun n => (bu n).global kc (fun w hw => (off n w hw).1)
  have ia := fun n j => (ba n j).global kc (fun w hw => (off n w hw).2 j)
  have weak := fun n => (law n).localize cv c kc sub ((bf n).integrable kc)
    ((ab n none).integrable kc)
  obtain ⟨z,hz,g,t⟩ := jump_compact ct pr pa away cf hm sym freq ph
    (fun n => (bu n).1) (fun n => (iu n).1) (fun n => (iu n).2.1)
    (fun n j => (ba n j).1) (fun n j => (ia n j).1) (fun n j => (ia n j).2.1)
    weak (fun n => (iu n).2.2.2) (fun n => Finset.sum_le_sum fun j _ => (ia n j).2.2.2)
    (fun n => (iu n).2.2.1) kc (fun n => Eventually.of_forall (off n))
  have eq : ∀ n x, observe P φ (localize χ (u n)) x = χ x * observe P φ (u n) x := by
    intro n x
    simp only [observe,mode,localize,Complex.real_smul,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun p => mul_left_comm _ _ _)
  simp_rw [eq] at t
  exact ⟨z,hz,g,t⟩
