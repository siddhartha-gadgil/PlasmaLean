/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.GyrotropicWallCompatibility
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Glancing kinetic traces rotationally symmetric about the material normal

N-366 studies the first angular Taylor coefficient that could survive
the short-return law. Liouville conservation removes its time dependence.
Codazzi contraction then gives a scalar first integral across parabolic
points. The last step uses analyticity in the pitch of the trace.
-/

public section
noncomputable section
namespace PlasmaLean.Design.GlancingPitchRigidity
open Set MeasureTheory Filter
open scoped Topology

/-- Divide the return equation by the positive flight length. Substitution
in the outgoing normal velocity eliminates even the pitch-dependent quadratic
normal acceleration. The cubic distance defect and its derivative are kept. -/
theorem return_cubic {u w l a b R D : ℝ}
    (hit : -u + a * l / 2 + b * l ^ 2 / 6 + R * l ^ 3 = 0)
    (slope : w = -u + a * l + b * l ^ 2 / 2 + D * l ^ 3) :
    w = u + b * l ^ 2 / 6 + (D - 2 * R) * l ^ 3 := by linarith

/-- Substitute the leading flight length and retain the next-order error. -/
theorem return_quadratic (u a b L : ℝ) (ha : a ≠ 0) :
    b / 6 * (2 * u / a + L * u ^ 2) ^ 2 =
      (2 * b / (3 * a ^ 2)) * u ^ 2 +
      u ^ 3 * (2 * b * L / (3 * a) + b * L ^ 2 * u / 6) := by
  field_simp
  ring

/-- The m-th power of a small relative pitch change contributes slope m c. -/
theorem pitch_power (m : ℕ) (c : ℝ) :
    HasDerivAt (fun u : ℝ => (1 + c * u) ^ m) ((m : ℝ) * c) 0 := by
  have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id' 0).const_mul c)).pow m
  simpa [Pi.pow_def, Pi.add_def] using h

/-- The residual is a trigonometric polynomial in the tangent direction.
Analytic continuation from one open returning arc suffices. -/
theorem extend_return_arc {res : ℝ → ℝ} (analytic : AnalyticOnNhd ℝ res univ)
    {x : ℝ} (arc : ∀ᶠ θ in 𝓝 x, res θ = 0) : ∀ θ, res θ = 0 := by
  intro θ
  exact analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ x) arc (mem_univ θ)

/-- Three distinct nearby directions determine the spatial and time
derivatives as smooth multiples of h, without dividing by h. The tangent
directions in their local orthonormal basis are (1,0),(c,s),(c,-s). -/
theorem three_directions {t x y h c s r rp rm : ℝ} (hc : c ≠ 1) (hs : s ≠ 0)
    (center : t + x = r * h) (left : t + c * x + s * y = rp * h)
    (right : t + c * x - s * y = rm * h) :
    x = ((rp + rm - 2 * r) / (2 * (c - 1))) * h ∧
    y = ((rp - rm) / (2 * s)) * h ∧
    t = (r - (rp + rm - 2 * r) / (2 * (c - 1))) * h := by
  have hx : x = (rp + rm - 2 * r) / (2 * (c - 1)) * h := by
    field_simp [sub_ne_zero.mpr hc]
    linarith
  have hy : y = (rp - rm) / (2 * s) * h := by
    field_simp
    linarith
  exact ⟨hx, hy, by rw [sub_mul]; linarith⟩

/-- Reversing the tangent direction separates the magnetic and geometric
terms, even for the transient Taylor coefficient. -/
theorem angular_parity {S L T J t x h k : ℝ}
    (plus : (S + L) * (t + x) + k * h * (T + J) = 0)
    (minus : (S - L) * (t - x) + k * h * (-T + J) = 0) :
    S * x + L * t + k * h * T = 0 ∧ S * t + L * x + k * h * J = 0 := by
  constructor <;> linarith

/-- The first-return equation transports h⁶ a^(2m) everywhere,
including directions with a = 0. Here m=k+1. -/
theorem liouville_transport (k : ℕ) {h a hdot adot : ℝ}
    (eqn : a * hdot + ((k + 1 : ℕ) : ℝ) / 3 * h * adot = 0) :
    6 * h ^ 5 * hdot * a ^ (2 * (k + 1)) +
      h ^ 6 * (2 * ((k + 1 : ℕ) : ℝ)) * a ^ (2 * k + 1) * adot = 0 := by
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ a]
  linear_combination (6 * h ^ 5 * a ^ (2 * k + 1)) * eqn

/-- Invariance of Liouville measure transfers transport along the
geodesic flow to conservation of the integral of this weight. -/
theorem conserved_weight {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (flow : X ≃ᵐ X) (preserve : MeasurePreserving flow μ μ)
    (initial final : X → ℝ) (transport : ∀ x, final (flow x) = initial x) :
    (∫ x, final x ∂μ) = ∫ x, initial x ∂μ := by
  rw [← preserve.integral_comp' final]
  simp only [transport]

/-- At three times Liouville conservation forces the local exponential
growth multiplier to be one on the positive weight. Multiplying the
convexity defect by r gives the nonnegative square W(r−1)². -/
theorem liouville_three_times {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] (W r : X → ℝ)
    (wcont : Continuous W) (rcont : Continuous r)
    (weight : ∀ x, 0 ≤ W x) (positive : ∀ x, 0 < r x)
    (iW : Integrable W μ) (iplus : Integrable (fun x => W x * r x) μ)
    (iminus : Integrable (fun x => W x / r x) μ)
    (plus : (∫ x, W x * r x ∂μ) = ∫ x, W x ∂μ)
    (minus : (∫ x, W x / r x ∂μ) = ∫ x, W x ∂μ) :
    ∀ x, W x ≠ 0 → r x = 1 := by
  let defect := fun x => W x * r x + W x / r x - (W x + W x)
  have id (x : X) : defect x * r x = W x * (r x - 1) ^ 2 := by
    dsimp [defect]
    field_simp [(positive x).ne']
    ring
  have hd : Integrable defect μ := (iplus.add iminus).sub (iW.add iW)
  have zero : (∫ x, defect x ∂μ) = 0 := by
    have i₁ : Integrable (fun x => W x * r x + W x / r x) μ := iplus.add iminus
    have i₂ : Integrable (fun x => W x + W x) μ := iW.add iW
    dsimp [defect]
    rw [integral_sub i₁ i₂, integral_add iplus iminus,
      integral_add iW iW, plus, minus, sub_self]
  have cont : Continuous defect :=
    ((wcont.mul rcont).add (wcont.div rcont fun x => (positive x).ne')).sub (wcont.add wcont)
  have sign : 0 ≤ defect := by
    intro x
    apply nonneg_of_mul_nonneg_left _ (positive x)
    rw [id]
    positivity [weight x]
  intro x nonzero
  have dx : defect x = 0 := by
    by_contra h
    exact (ne_of_gt (integral_pos_of_integrable_nonneg_ne_zero cont hd sign h)) zero
  have prod := id x
  rw [dx, zero_mul] at prod
  have sq := (mul_eq_zero.mp prod.symm).resolve_left nonzero
  exact sub_eq_zero.mp (by simpa using sq)

/-- The first Taylor coefficient cannot evolve at any point admitting a
direction of nonzero glancing acceleration. The exponent represents the
advance by a positive time inside the gate. -/
theorem liouville_rate_vanish {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] (h a A : X → ℝ) (m : ℕ) {step : ℝ}
    (positive : 0 < step) (hc : Continuous h) (ac : Continuous a) (rate : Continuous A)
    (W r : X → ℝ) (weight : W = fun x => h x ^ 6 * (a x ^ m) ^ 2)
    (growth : r = fun x => Real.exp (step * A x))
    (iW : Integrable W μ) (iplus : Integrable (fun x => W x * r x) μ)
    (iminus : Integrable (fun x => W x / r x) μ)
    (plus : (∫ x, W x * r x ∂μ) = ∫ x, W x ∂μ)
    (minus : (∫ x, W x / r x ∂μ) = ∫ x, W x ∂μ) :
    ∀ x, a x ≠ 0 → A x * h x = 0 := by
  subst W r
  have eqn := liouville_three_times μ _ _ (by fun_prop) (by fun_prop)
    (fun x => by positivity) (fun x => Real.exp_pos _) iW iplus iminus plus minus
  intro x nonzero
  by_cases hzero : h x = 0
  · simp [hzero]
  have hw : h x ^ 6 * (a x ^ m) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hzero) (pow_ne_zero _ (pow_ne_zero _ nonzero))
  have slope : step * A x = 0 := Real.exp_injective (by simpa using eqn x hw)
  rw [(mul_eq_zero.mp slope).resolve_left positive.ne', zero_mul]

/-- Commuting the time and spatial derivatives in the half-turn route
leaves the curvature-ratio gradient times the putative coefficient. -/
theorem commuting_ratio {S C dC h hx ht hxt V B : ℝ} (speed : V ≠ 0)
    (space : S * hx + B * h = 0) (time : ht = V * C * h)
    (mixed : hxt = V * (dC * h + C * hx)) (differentiate : S * hxt + B * ht = 0) :
    S * dC * h = 0 := by
  rw [time, mixed] at differentiate
  have eqn : V * (S * dC * h) = 0 := by linear_combination differentiate - V * C * space
  exact (mul_eq_zero.mp eqn).resolve_left speed

/-- Polarization in two dimensions via four real samples. These are
components of 3 sym(S ⊗ dh) + m h ∇S after Codazzi symmetry. -/
theorem stationary_polarization {a b c x y u D E F G : ℝ}
    (cubic : ∀ s t : ℝ, 3 * (a * s ^ 2 + 2 * b * s * t + c * t ^ 2) * (x * s + y * t) +
      u * (D * s ^ 3 + 3 * E * s ^ 2 * t + 3 * F * s * t ^ 2 + G * t ^ 3) = 0) :
    3 * a * x + u * D = 0 ∧ a * y + 2 * b * x + u * E = 0 ∧
      c * x + 2 * b * y + u * F = 0 ∧ 3 * c * y + u * G = 0 := by
  have e₁ := cubic 1 0
  have e₂ := cubic 0 1
  have e₃ := cubic 1 1
  have e₄ := cubic 1 (-1)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The contractions by adj(S) remain valid at det(S)=0. Component
labels D,E,F,G denote the four independent entries of the Codazzi tensor. -/
theorem codazzi_contraction {a b c x y u D E F G : ℝ}
    (e₁ : 3 * a * x + u * D = 0) (e₂ : a * y + 2 * b * x + u * E = 0)
    (e₃ : c * x + 2 * b * y + u * F = 0) (e₄ : 3 * c * y + u * G = 0) :
    4 * (a * c - b ^ 2) * x + u * (c * D + a * F - 2 * b * E) = 0 ∧
    4 * (a * c - b ^ 2) * y + u * (c * E + a * G - 2 * b * F) = 0 := by
  constructor
  · linear_combination c * e₁ - 2 * b * e₂ + a * e₃
  · linear_combination c * e₂ - 2 * b * e₃ + a * e₄

/-- With integer powers h⁴K^m has zero derivative even at parabolic
points. This avoids dividing by the Gaussian curvature. -/
theorem curvature_first_integral (k : ℕ) {h K dh dK : ℝ}
    (eqn : 4 * K * dh + ((k + 1 : ℕ) : ℝ) * h * dK = 0) :
    4 * h ^ 3 * dh * K ^ (k + 1) + h ^ 4 * ((k + 1 : ℕ) : ℝ) * K ^ k * dK = 0 := by
  rw [pow_succ K]
  linear_combination h ^ 3 * K ^ k * eqn

/-- A parabolic point pins the scalar invariant. Density of nonzero
Gaussian curvature then extends vanishing to all points by continuity. -/
theorem parabolic_rigidity {X : Type*} [TopologicalSpace X] (h K : X → ℝ)
    (m : ℕ) (hm : m ≠ 0) (hc : Continuous h) (dense : Dense {x | K x ≠ 0})
    (parabolic : ∃ y, K y = 0) (constant : ∀ x y, h x ^ 4 * K x ^ m = h y ^ 4 * K y ^ m) :
    h = 0 := by
  obtain ⟨y, hy⟩ := parabolic
  have vanish : EqOn h 0 {x | K x ≠ 0} := by
    intro x hx
    have eqn := constant x y
    rw [hy, zero_pow hm, mul_zero] at eqn
    have sq := (mul_eq_zero.mp eqn).resolve_right (pow_ne_zero _ hx)
    simpa using sq
  exact funext fun x => vanish.closure hc continuous_zero (dense x)

/-- Analyticity must include grazing. Vanishing of every ordinary
Taylor derivative of the residual at zero then kills the whole shell. -/
theorem analytic_pitch_flat {f : ℝ → ℝ} {I : Set ℝ} (analytic : AnalyticOnNhd ℝ f I)
    (connected : IsPreconnected I) (origin : 0 ∈ I)
    (flat : ∀ k : ℕ, iteratedDeriv k f 0 = 0) : EqOn f 0 I := by
  have order : analyticOrderAt f 0 = ⊤ := by
    rw [ENat.eq_top_iff_forall_ge]
    intro n
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analytic 0 origin)).mpr
      (fun i _ => flat i)
  exact analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero connected origin
    (analyticOrderAt_eq_top.mp order)

/-- On the nominal half-turn an analytic odd diagnostic nonzero somewhere
cannot be locally proportional to an analytic even diagnostic. This is a
second route for that specific guide. -/
theorem half_turn_ratio {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Set X} (J S : X → ℝ) (σ : X → X) (image : ∀ x ∈ Ω, σ x ∈ Ω)
    (analyticJ : AnalyticOnNhd ℝ J Ω) (analyticS : AnalyticOnNhd ℝ S Ω)
    (connected : IsPreconnected Ω) (odd : ∀ x ∈ Ω, J (σ x) = -J x)
    (even : ∀ x ∈ Ω, S (σ x) = S x) (nontrivial : ∃ x ∈ Ω, J x ≠ 0)
    {z : X} (hz : z ∈ Ω) (c : ℝ) :
    ¬ (∀ᶠ x in 𝓝 z, J x = c * S x) := by
  intro patch
  have rhs : AnalyticOnNhd ℝ (fun x => c * S x) Ω :=
    fun x hx => analyticAt_const.mul (analyticS x hx)
  have eqn := analyticJ.eqOn_of_preconnected_of_eventuallyEq rhs connected hz patch
  obtain ⟨x, hx, nonzero⟩ := nontrivial
  have atX := eqn hx
  have mirrored := eqn (image x hx)
  change J x = c * S x at atX
  change J (σ x) = c * S (σ x) at mirrored
  rw [odd x hx, even x hx] at mirrored
  exact nonzero (by linarith)

/-- A contracting sequence of equal trace readings reaches the common
grazing value by uniform continuity, even if the base point moves.
The estimate uses the actual pitch recurrence at each loop. -/
theorem contraction_to_grazing (pitch reading : ℕ → ℝ) {κ c : ℝ}
    (hk : 0 ≤ κ) (contract : κ < 1)
    (step : ∀ n, pitch (n + 1) ≤ κ * pitch n) (equal : ∀ n, reading (n + 1) = reading n)
    (continuousTrace : ∀ ε > 0, ∃ δ > 0, ∀ n, pitch n < δ → |reading n - c| < ε) :
    reading 0 = c := by
  have bound (n : ℕ) : pitch n ≤ κ ^ n * pitch 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ ≤ κ * pitch n := step n
        _ ≤ κ * (κ ^ n * pitch 0) := mul_le_mul_of_nonneg_left ih hk
        _ = _ := by ring
  have invariant (n : ℕ) : reading n = reading 0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (equal n).trans ih
  have limit : Tendsto (fun n : ℕ => κ ^ n * pitch 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk contract).mul_const (pitch 0)
  by_contra ne
  have gap : 0 < |reading 0 - c| := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨δ, hδ, modulus⟩ := continuousTrace _ gap
  obtain ⟨n, hn⟩ := (limit.eventually_lt_const hδ).exists
  have close := modulus n ((bound n).trans_lt hn)
  rw [invariant n] at close
  exact (lt_irrefl _) close

/-- An actual constant glancing band seeds the identity theorem in the
interior. Continuity at the endpoints then supplies the full closed
pitch shell, even if the trace has no analytic extension through grazing. -/
theorem analytic_from_band {f : ℝ → ℝ} {width c : ℝ} (positive : 0 < width)
    (within : width ≤ 1) (band : EqOn f (fun _ => c) (Ioo 0 width))
    (analytic : AnalyticOnNhd ℝ f (Ioo 0 1)) (endpoints : ContinuousOn f (Icc 0 1)) :
    EqOn f (fun _ => c) (Icc 0 1) := by
  have seed : width / 2 ∈ Ioo 0 width := ⟨by linarith, by linarith⟩
  have germ : f =ᶠ[𝓝 (width / 2)] (fun _ => c) := by
    filter_upwards [isOpen_Ioo.mem_nhds seed] with x hx
    exact band hx
  have interior := analytic.eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_const) isPreconnected_Ioo
    (show width / 2 ∈ Ioo 0 1 from ⟨seed.1, seed.2.trans_le within⟩) germ
  exact interior.of_subset_closure endpoints continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)])

/-- The normal squared-cosine moment on a constant pitch band is
exactly one third of its width squared times the unweighted mass. -/
theorem band_moment (δ c : ℝ) :
    3 * (∫ u in (0 : ℝ)..δ, c * u ^ 2) = δ ^ 2 * (∫ _ in (0 : ℝ)..δ, c) := by
  rw [intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const]
  simp
  ring

/-- The complement of a band has u² at least δ². Together the two
pieces imply Pnn ≥ δ² p and hence a measurable upper bound on width. -/
theorem band_pressure {δ p P band outside bandNormal outsideNormal : ℝ}
    (hp : 0 < p) (mass : band + outside = 3 * p)
    (part : bandNormal + outsideNormal = P) (nonneg : 0 ≤ outside)
    (flat : 3 * bandNormal = δ ^ 2 * band) (tail : δ ^ 2 * outside ≤ outsideNormal)
    (cap : P < 0.000323 * p) : δ ^ 2 * p ≤ P ∧ δ < 0.018 := by
  have inequality : δ ^ 2 * p ≤ P := by
    nlinarith [congrArg (fun z : ℝ => δ ^ 2 * z) mass, mul_nonneg (sq_nonneg δ) nonneg]
  refine ⟨inequality, ?_⟩
  by_contra! large
  have sq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.018) large 2
  nlinarith [mul_le_mul_of_nonneg_right sq hp.le]

/-- The same band has fractional angular moment (3/5)δ^(2/3) per
unit angular mass, the quantity measured by the stronger N-356 test. -/
theorem fractional_band_moment {δ : ℝ} (hδ : 0 ≤ δ) (c : ℝ) :
    (∫ u in (0 : ℝ)..δ, c * u ^ (2 / 3 : ℝ)) =
    (3 / 5) * δ ^ (2 / 3 : ℝ) * (∫ _ in (0 : ℝ)..δ, c) := by
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
    Real.rpow_add' hδ (by norm_num : (2 / 3 : ℝ) + 1 ≠ 0), Real.rpow_one,
    Real.zero_rpow (by norm_num : (2 / 3 : ℝ) + 1 ≠ 0), intervalIntegral.integral_const]
  simp
  ring

/-- If the constant band has a common width on every pressure-bearing
shell, its width must be below 2.4 millionths under the N-356 budget. -/
theorem fractional_width {δ J : ℝ} (hδ : 0 ≤ δ)
    (band : (3 / 5) * δ ^ (2 / 3 : ℝ) ≤ J) (budget : J < 0.00010732) :
    δ < 2.4e-6 := by
  have cut : δ ^ (2 / 3 : ℝ) < 5 * 0.00010732 / 3 := by linarith
  have cubed := pow_lt_pow_left₀ cut (Real.rpow_nonneg hδ _) (by norm_num : (3 : ℕ) ≠ 0)
  have id : (δ ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = δ ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ]
    norm_num
  rw [id] at cubed
  by_contra! high
  have sq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.4e-6) high 2
  nlinarith

/-- Scalar pressure now follows from full material angular isotropy.
The material moments retain their proper half-space gross-flux meaning. -/
theorem operating_incidence (wall : HarmonicPulseWallExclusion.WallMoments)
    (isotropic : wall.scalar = wall.normal) (operating : 429000 ≤ wall.scalar) :
    104000000 < wall.gross :=
  GyrotropicWallCompatibility.isotropic_operating_readout wall isotropic operating

end PlasmaLean.Design.GlancingPitchRigidity
