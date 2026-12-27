/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphVelocityAverageRotation
public import PlasmaLean.Design.CircularMovingGraphAngularStep

/-! # Localized kinetic weak law -/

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

/-- Convention for the Fourier derivative multiplier. -/
def σ : ℂ := -2 * π * Complex.I

omit [MeasurableSpace E] [BorelSpace E] in
private theorem localWave {K : Set E} (cp : IsCompact K) (x : E) :
    ∃ b : E → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ ∀ y ∈ K,
      b y = (𝐞 (-⟪y,x⟫) : ℂ) ∧ ∀ v, fderiv ℝ b y v = σ * (𝐞 (-⟪y,x⟫) : ℂ) * ⟪v,x⟫ := by
  obtain ⟨r,hr⟩ := cp.isBounded.subset_ball 0
  let χ : ContDiffBump (0 : E) := ⟨|r|+1,|r|+2,by positivity,by linarith⟩
  let G := fun y => (𝐞 (-⟪x,y⟫) : ℂ)
  have c : ContDiff ℝ ∞ G := by
    unfold G
    simp_rw [fourierChar_apply]
    exact ((Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞ (fun y => 2 * π * -⟪x,y⟫) from contDiff_const.mul (contDiff_const.inner ℝ contDiff_id).neg)).mul contDiff_const).cexp
  let b := (Complex.ofReal ∘ χ) * G
  refine ⟨b,(Complex.ofRealCLM.contDiff.comp χ.contDiff).mul c,
    (χ.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)).mul_right,fun y hy => ?_⟩
  have t : b =ᶠ[𝓝 y] G := by
    have z : y ∈ ball (0 : E) χ.rIn := ball_subset_ball (by
      change r ≤ |r|+1; linarith [le_abs_self r]) (hr hy)
    filter_upwards [isOpen_ball.mem_nhds z] with w hw
    simp [b,χ.one_of_mem_closedBall (ball_subset_closedBall hw)]
  rw [t.eq_of_nhds,t.fderiv_eq,real_inner_comm x y]
  refine ⟨rfl,fun v => ?_⟩
  have d := hasFDerivAt_fourierChar_neg_bilinear_right (innerSL ℝ) x y
  unfold G
  erw [d.fderiv]
  simp [σ,real_inner_comm x v]
  rfl

variable {P m : ℝ} {φ : Space → ℝ} {ι : Type} [Fintype ι]

/-- Localized transport tested against compact smooth functions of space-time
and momentum. Source signs are included in the signed coefficients. -/
def WeakLaw (P : ℝ) (φ : Space → ℝ) (v : Space → E)
    (f : E × Space → ℂ) (a : ι → E × Space → ℂ) (D : ι → (Space → ℝ) → Space → ℝ) :=
  ∀ b : E → ℂ, ContDiff ℝ ∞ b → HasCompactSupport b →
    ∀ ψ : Space → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ tsupport φ →
    (∫ w, fderiv ℝ b w.1 (v w.2) * (ψ w.2 • f w) ∂volume.prod (ν P)) =
      ∑ j, ∫ w, b w.1 * (D j ψ w.2 • a j w) ∂volume.prod (ν P)

variable {v : Space → E} {f : E × Space → ℂ} {a : ι → E × Space → ℂ}
  {D : ι → (Space → ℝ) → Space → ℝ}

theorem WeakLaw.stream (weak : WeakLaw P φ v f a D)
    {K : Set E} (cp : IsCompact K)
    (loc : ∀ᵐ w ∂volume.prod (ν P), w.1 ∉ K → f w = 0 ∧ ∀ j, a j w = 0)
    {τ : E → ℝ} {k : E → Space} (sym : ∀ p x, ⟪v p,x⟫ = symbol m (τ x) (k x) p)
    (ms : ∀ j, Measurable (a j)) (fi : ∀ j, Integrable (a j) (volume.prod (ν P)))
    (sq : ∀ j, MemLp (a j) 2 (volume.prod (ν P)))
    {H : ℝ}
    (ct : ∀ ψ : Space → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ tsupport φ → ∀ j, Continuous (D j ψ))
    (bd : ∀ ψ : Space → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ tsupport φ →
      ∀ C : ℝ, 0 ≤ C → (∀ p ∈ closedBall (0 : Space) P, ∀ i : ℕ, i ≤ 2 →
        ‖iteratedFDeriv ℝ i ψ p‖ ≤ C) →
      ∀ j, ∀ p ∈ closedBall (0 : Space) P, ‖D j ψ p‖ ≤ H*C) :
    Stream m P H τ k φ f (fun j w => σ⁻¹ * a j w) D := by
  refine ⟨fun j => measurable_const.mul (ms j),fun j => (fi j).const_mul _,
    fun j => (sq j).const_mul _,ct,bd,fun ψ c sp x => ?_⟩
  obtain ⟨b,cb,kb,eq⟩ := localWave cp x
  have z : σ ≠ 0 := by unfold σ; exact mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have r := congrArg (fun y => σ⁻¹ * y) (weak b cb kb ψ c sp)
  simp only [← integral_const_mul,Finset.mul_sum] at r
  refine Eq.trans ?_ (r.trans ?_)
  · refine integral_congr_ae (loc.mono fun w h => ?_)
    dsimp only
    by_cases y : w.1 ∈ K
    · rw [(eq _ y).2,sym,Circle.smul_def,smul_eq_mul,Complex.real_smul,Complex.real_smul]
      push_cast
      field_simp
    · simp [(h y).1]
  · refine Finset.sum_congr rfl fun j _ => integral_congr_ae (loc.mono fun w h => ?_)
    dsimp only
    by_cases y : w.1 ∈ K
    · rw [(eq _ y).1,Circle.smul_def,smul_eq_mul,Complex.real_smul,Complex.real_smul]
      ring
    · simp [(h y).2 j]

/-- Channels for the localized source, three momentum divergences, and angular jump. -/
abbrev Channel := Option (Option (Fin 3))

def tests (ρ : ℝ → ℝ) (h : ℝ) (j : Channel) (ψ : Space → ℝ) (p : Space) : ℝ :=
  match j with
  | none => ψ p
  | some none => jumps ρ h ψ p
  | some (some i) => fderiv ℝ ψ p (EuclideanSpace.single i 1)

theorem tests_bound {ρ : ℝ → ℝ} (ct : ContinuousOn ρ (Ioi 0))
    (pr : ∀ r > 0, 0 ≤ ρ r) {r : ℝ} (pa : 0 < r)
    (away : ∀ p ∈ tsupport φ, r ≤ ‖p‖) (P : ℝ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ h : ℝ, 0 < h →
      ∀ ψ : Space → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ tsupport φ →
      (∀ j, Continuous (tests ρ h j ψ)) ∧
      ∀ C : ℝ, 0 ≤ C → (∀ p ∈ closedBall (0 : Space) P, ∀ i : ℕ, i ≤ 2 →
        ‖iteratedFDeriv ℝ i ψ p‖ ≤ C) →
      ∀ j, ∀ p ∈ closedBall (0 : Space) P, ‖tests ρ h j ψ p‖ ≤ H*C := by
  obtain ⟨H,pH,b⟩ := jumps_annulus ct pr pa P
  refine ⟨max 1 H,by positivity,fun h ph ψ c sp => ?_⟩
  have z : ∀ p, ‖p‖ < r → ψ p = 0 := by
    intro p lt
    by_contra ne
    exact lt.not_ge (away p (sp (subset_tsupport ψ ne)))
  have u := b h ph ψ c z
  constructor
  · rintro (_|(_|j))
    · exact c.continuous
    · exact u.1
    · exact (c.continuous_fderiv (by simp)).clm_apply continuous_const
  intro C pc bd
  have l : C ≤ max 1 H * C := le_mul_of_one_le_left pc (le_max_left _ _)
  rintro (_|(_|j)) p hp
  · exact le_trans (by simpa [tests] using bd p hp 0 (by norm_num)) l
  · exact (u.2 C pc bd p hp).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) pc)
  · have y := bd p hp 1 (by norm_num)
    rw [norm_iteratedFDeriv_one] at y
    exact le_trans (by simpa [tests] using (fderiv ℝ ψ p).le_of_opNorm_le y (EuclideanSpace.single j (1:ℝ))) l

/-- Averaging compactness for compactly localized weak transport equations at
arbitrarily small angular jump steps. No uniform bound on the jump rate is required. -/
theorem jump_compact {ρ : ℝ → ℝ} (ct : ContinuousOn ρ (Ioi 0))
    (pr : ∀ r > 0, 0 ≤ ρ r) {r : ℝ} (pa : 0 < r)
    (away : ∀ p ∈ tsupport φ, r ≤ ‖p‖) (c : ContDiff ℝ ∞ φ) (hm : 0 < m)
    {τ : E → ℝ} {k : E → Space} (sym : ∀ p x, ⟪v p,x⟫ = symbol m (τ x) (k x) p)
    (freq : ∀ x, ‖x‖ ≤ |τ x| + ‖k x‖)
    {u : ℕ → E × Space → ℂ} {a : ℕ → Channel → E × Space → ℂ} {h : ℕ → ℝ}
    (ph : ∀ n, 0 < h n)
    (meas : ∀ n, Measurable (u n))
    (i : ∀ n, Integrable (u n) (volume.prod (ν P)))
    (l : ∀ n, MemLp (u n) 2 (volume.prod (ν P)))
    (ms : ∀ n j, Measurable (a n j)) (fi : ∀ n j, Integrable (a n j) (volume.prod (ν P)))
    (sq : ∀ n j, MemLp (a n j) 2 (volume.prod (ν P)))
    (law : ∀ n, WeakLaw P φ v (u n) (a n) (tests ρ (h n)))
    {M N B : ℝ} (bd : ∀ n, (∫ w, ‖u n w‖^2 ∂volume.prod (ν P)) ≤ M)
    (ab : ∀ n, (∑ j, ∫ w, ‖a n j w‖^2 ∂volume.prod (ν P)) ≤ N)
    (dom : ∀ n, (∫ w, ‖u n w‖ ∂volume.prod (ν P)) ≤ B)
    {K : Set E} (cp : IsCompact K)
    (loc : ∀ n, ∀ᵐ w ∂volume.prod (ν P), w.1 ∉ K → u n w = 0 ∧ ∀ j, a n j w = 0) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ g : Lp ℂ 2 (volume : Measure E),
      Tendsto (fun n => ∫ x, ‖observe P φ (u (r n)) x - g x‖^2) atTop (𝓝 0) := by
  obtain ⟨H,_,b⟩ := tests_bound ct pr pa away P
  have s := fun n => (law n).stream cp (loc n) sym (ms n) (fi n) (sq n) (H := H)
    (fun ψ d sp => (b _ (ph n) ψ d sp).1) (fun ψ d sp => (b _ (ph n) ψ d sp).2)
  refine compact c hm freq meas i l s (M := M + factor Channel P H * (‖σ⁻¹‖^2*N))
    ?_ dom cp (fun n => (loc n).mono fun _ hw off => (hw off).1)
  intro n
  refine add_le_add (bd n) (mul_le_mul_of_nonneg_left ?_ (by unfold factor; positivity))
  simp only [norm_mul,mul_pow,integral_const_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (ab n) (sq_nonneg _)


/-- Space-time for the physical three-dimensional transport problem. -/
abbrev Spacetime := WithLp 2 (ℝ × Space)

/-- Time direction together with the relativistic transport velocity. -/
def drift (m : ℝ) (p : Space) : Spacetime := WithLp.toLp 2 (1,V m p)

theorem drift_symbol (m : ℝ) (p : Space) (x : Spacetime) :
    ⟪drift m p,x⟫ = symbol m x.fst x.snd p := by
  rw [WithLp.prod_inner_apply]
  change ⟪(1:ℝ),x.fst⟫ + ⟪V m p,x.snd⟫ = _
  simp [symbol]

theorem drift_frequency (x : Spacetime) : ‖x‖ ≤ |x.fst| + ‖x.snd‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [WithLp.prod_norm_sq_eq_of_L2,Real.norm_eq_abs]
  nlinarith [mul_nonneg (abs_nonneg x.fst) (norm_nonneg x.snd)]
