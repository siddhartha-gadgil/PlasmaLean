/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWindowGeometry

/-! # Thermal band contracts with full coverage on an elementary local window -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Kinetic.GCLittlejohn Kinetic.VacuumLittlejohnLocal Contract Fields
open scoped RealInnerProductSpace
local notation "State" => Euclid3 × ℝ
variable {p : Poly}

variable {g : Flow p π} {θ : ℝ} (D : PhaseData g θ)

/-- The support tests only position. The energy and pitch windows are
closed intervals and the required fraction is one. -/
def windowSpec (p : Poly) (θ L m q T r t R d e₀ e₁ : ℝ) : BandSpec where
  m := m
  q := q
  ν := thermalMeasure (L • target p) m T
  support := spatialSupport θ R
  energy := Icc e₀ e₁
  pitch := Icc ((centralPitch θ-d)/L) ((centralPitch θ+d)/L)
  axis := bandAxis
  horizon := t
  excursion := r
  minFraction := 1

theorem windowSpec_eq {L : ℝ} (hl : 0 < L) (θ m q T r t R d e₀ e₁ : ℝ) :
    windowSpec p θ L m q T r t R d e₀ e₁ =
      bandSpec p L m q T r t (spatialSupport θ R) (Icc e₀ e₁) (pitchWindow θ d) 1 := by
  have ss : rescaleBirth L '' spatialSupport θ R = spatialSupport θ R := by
    ext b
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    intro hb
    exact ⟨(b.1,b.2.1,b.2.2*L),hb,by simp [rescaleBirth,mul_div_cancel_right₀ _ hl.ne']⟩
  have pp : (fun x => x/L) '' pitchWindow θ d =
      Icc ((centralPitch θ-d)/L) ((centralPitch θ+d)/L) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨div_le_div_of_nonneg_right hy.1 hl.le,div_le_div_of_nonneg_right hy.2 hl.le⟩
    intro hx
    exact ⟨x*L,⟨(div_le_iff₀ hl).mp hx.1,(le_div_iff₀ hl).mp hx.2⟩,
      mul_div_cancel_right₀ _ hl.ne'⟩
  unfold windowSpec bandSpec
  rw [ss,pp]

/-- Every sufficiently small position and pitch window works, with
widths fixed before the charge, temperature and horizon are chosen. -/
def WindowLaw (p : Poly) (θ m r R d M : ℝ) : Prop :=
  ∀ R' d' : ℝ, 0 < R' → R' ≤ R → 0 < d' → d' ≤ d →
    ∀ e₀ e₁ : ℝ, 0 < e₀ → e₀ < e₁ → e₁ ≤ M →
      ∀ q T t : ℝ, q ≠ 0 → 0 < T → 0 < t →
        ∀ᶠ L : ℝ in atTop, BandContract (windowSpec p θ L m q T r t R' d' e₀ e₁) (L • target p)

include D in
private theorem mass_positive (hh : IsHarmonic p) (hp : Seed.Fits p)
    {m R d e₀ e₁ : ℝ} (hm : 0 < m) (rp : 0 < R) (dp : 0 < d)
    (ep : 0 < e₀) (lt : e₀ < e₁) (T : ℝ) :
    0 < thermalMeasure (target p) m T (referenceSet p θ R m e₀ e₁ d) := by
  let μ := (e₀+e₁)/2 / (2-cos θ)
  have a : 0 < 2-cos θ := by linarith [cos_le_one θ]
  have mp : 0 < μ := div_pos (by linarith) a
  have e : Icc e₀ e₁ ∈ 𝓝 (μ*(2-cos θ)) := by
    unfold μ
    rw [div_mul_cancel₀ _ a.ne']
    exact Icc_mem_nhds (by linarith) (by linarith)
  have near := D.reference_near hh hp hm mp (support_near θ μ rp) e
    (I := pitchWindow θ d) (Icc_mem_nhds (sub_lt_self _ dp) (lt_add_of_pos_right _ dp))
  have v := (D.state_valid hh hp π).self_of_nhds
  rw [D.center_state] at v
  have vac : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
  exact thermalMeasure_pos m T (b := mirrorCenter θ μ)
    (vac.contDiffOn.contDiffAt (vac.isOpen.mem_nhds v.1)).continuousAt v.2 near

/-- Every birth in the elementary window is trapped and the window has
finite, positive thermal mass. All partial solutions satisfy the excursion bound. -/
theorem window_law (hh : IsHarmonic p) (hp : Seed.Fits p) (h : D.TimeHorizon)
    {m r M : ℝ} (hm : 0 < m) (hr : 0 < r) (_hM : 0 < M) :
    ∃ R d : ℝ, 0 < R ∧ 0 < d ∧ d < centralPitch θ ∧ WindowLaw p θ m r R d M := by
  let K := √(2*centralPitch θ*M/m) + 1
  have kp : 0 < K := by unfold K; positivity
  obtain ⟨U,hu,control⟩ := D.uniform_duration hh hp h hm hr kp
  obtain ⟨R,d,rp,dp,cap,cont,geom⟩ := D.window_near hh hp hu
  refine ⟨R,d,rp,dp,cap,?_⟩
  intro R' d' rp' rad dp' wid e₀ e₁ ep lt le q T t hq _ ht
  obtain ⟨eq,prop⟩ := geom R' d' m e₀ e₁ rad dp' wid hm ep
  have cb := fun x hx => cont x (Metric.closedBall_subset_closedBall rad hx)
  have comp : IsCompact (referenceSet p θ R' m e₀ e₁ d') := by
    rw [eq]
    exact window_compact hm ep lt (sub_pos.mpr (wid.trans_lt cap)) (by linarith) cb
  have fin := thermalMeasure_finite (B := target p) m T comp (fun b hb => cb b.1 hb.1)
  have pos := D.mass_positive hh hp hm rp' dp' ep lt T
  have ev : ∀ᶠ L : ℝ in atTop, ∀ b ∈ referenceSet p θ R' m e₀ e₁ d',
      TubeOrbit p m (L*q) r t b := by
    filter_upwards [control q hq t ht] with L hl b hb
    rw [eq] at hb
    obtain ⟨label,mp,bd⟩ := prop b hb
    refine hl b mp ?_ label
    have a : b.2.2 ≤ 2*centralPitch θ*M :=
      bd.trans (mul_le_mul_of_nonneg_left le (mul_nonneg (by norm_num) (centralPitch_pos θ).le))
    exact (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right a hm.le)).trans_lt (lt_add_one _)
  have full := full_band hm hr hq hh (support_near θ 1 rp') ht
    comp.measurableSet fin pos ev
  filter_upwards [full,eventually_gt_atTop (0:ℝ)] with L good hl
  rw [windowSpec_eq hl]
  exact good

end PlasmaLean.Circular.Construction.Flow.PhaseData
