/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.FieldDerivative
public import PlasmaLean.Theory.Stability.TiltedWallPulse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # Momentum parity and the frozen electric transport equation

At one physical time two antipodal kinetic equations determine the derivative
along the auxiliary electric-only vector field. Relativistic speeds give a
quadratic-in-path-time displacement error with a factor decreasing at large
launch momentum. A mean-value theorem samples the odd forcing on this chord.
The auxiliary parameter never advances the time of the physical pulse. -/

public section
noncomputable section
namespace PlasmaLean.Kinetic.EvenFuelTransport

open Fields Set

/-- The derivative of a locally even phase density at reflected momentum.
The spatial tangent is unchanged and the momentum tangent is reversed. -/
theorem reflected_differential {f : Space × Space → ℝ} {x p : Space}
    {D R : (Space × Space) →L[ℝ] ℝ} (hp : HasFDerivAt f D (x, p))
    (hn : HasFDerivAt f R (x, -p))
    (even : (fun z : Space × Space => f (z.1, -z.2)) =ᶠ[nhds (x, p)] f)
    (a b : Space) : R (a, -b) = D (a, b) := by
  let flip : (Space × Space) →L[ℝ] (Space × Space) :=
    (ContinuousLinearMap.fst ℝ Space Space).prod (-(ContinuousLinearMap.snd ℝ Space Space))
  have composed := (hn.comp (x, p) flip.hasFDerivAt)
  have orig : HasFDerivAt f (R.comp flip) (x, p) := composed.congr_of_eventuallyEq even.symm
  exact DFunLike.congr_fun (orig.unique hp) (a, b)

/-- Half the difference of antipodal kinetic equations. Here E and M already
include the signed charge, and M is the magnetic force at positive momentum. -/
theorem antipodal_equations {D R : (Space × Space) →L[ℝ] ℝ}
    {v E M : Space} {tp tm sp sm : ℝ}
    (reflect : ∀ a b, R (a, -b) = D (a, b))
    (pos : tp + D (v, E + M) = sp) (neg : tm + R (-v, E - M) = sm) :
    D (v, E) = ((sp - sm) - (tp - tm)) / 2 := by
  have n := reflect (-v) (M - E)
  rw [neg_sub] at n
  have hp : (v, E + M) = (v, E) + (0, M) := by simp
  have hm : (-v, M - E) = -(v, E) + (0, M) := by
    ext <;> simp [sub_eq_add_neg, add_comm]
  rw [hp, map_add] at pos
  rw [n, hm, map_add, map_neg] at neg
  linarith only [pos, neg]

/-- The even temporal derivative and source of a sustained even solution give
zero frozen transport derivative, also for a nonsymmetric velocity ellipsoid. -/
theorem frozen_transport_zero {D R : (Space × Space) →L[ℝ] ℝ}
    {v E M : Space} {time source : ℝ}
    (reflect : ∀ a b, R (a, -b) = D (a, b))
    (pos : time + D (v, E + M) = source)
    (neg : time + R (-v, E - M) = source) : D (v, E) = 0 := by
  simpa using antipodal_equations reflect pos neg

/-- The exact impulse-to-velocity denominator in SI is sqrt((mc)²+|p|²). -/
@[expose] def shell (a : ℝ) (p : Space) : ℝ := Real.sqrt (a ^ 2 + ‖p‖ ^ 2)

/-- Laboratory velocity in SI; a is mc, not rest energy. -/
@[expose] def velocity (c a : ℝ) (p : Space) : Space := (c / shell a p) • p

private theorem shell_pos {a : ℝ} (ha : 0 < a) (p : Space) : 0 < shell a p := by
  unfold shell
  positivity

private theorem norm_le_shell (a : ℝ) (p : Space) : ‖p‖ ≤ shell a p := by
  unfold shell
  exact Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg a])

/-- Reverse triangle inequality for the relativistic energy denominator. -/
theorem shell_difference (a : ℝ) (p q : Space) : |shell a p - shell a q| ≤ ‖p - q‖ := by
  let z : ℂ := ⟨a, ‖p‖⟩
  let w : ℂ := ⟨a, ‖q‖⟩
  have h := abs_norm_sub_norm_le z w
  have sz : ‖z‖ = shell a p := Complex.norm_eq_sqrt_sq_add_sq z
  have sw : ‖w‖ = shell a q := Complex.norm_eq_sqrt_sq_add_sq w
  have diff : ‖z - w‖ = |‖p‖ - ‖q‖| := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp [z, w, Real.sqrt_sq_eq_abs]
  rw [sz, sw, diff] at h
  exact h.trans (abs_norm_sub_norm_le p q)

/-- A global velocity increment measured against the *reference* momentum's
energy denominator. The estimate does not require small impulse. -/
theorem velocity_increment {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (p q : Space) :
    ‖velocity c a p - velocity c a q‖ ≤ (2 * c / shell a q) * ‖p - q‖ := by
  let s := shell a p
  let d := shell a q
  have hs : 0 < s := shell_pos ha p
  have hd : 0 < d := shell_pos ha q
  have iden : d • (velocity c a p - velocity c a q) =
      c • (((d - s) / s) • p + (p - q)) := by
    simp only [velocity, smul_sub, smul_add, smul_smul]
    change (d * (c / s)) • p - (d * (c / d)) • q =
      (c * ((d - s) / s)) • p + (c • p - c • q)
    rw [show d * (c / d) = c by field_simp]
    rw [show d * (c / s) = c * ((d - s) / s) + c by field_simp; ring, add_smul]
    abel
  have b : ‖((d - s) / s) • p‖ ≤ ‖p - q‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hs]
    calc
      _ ≤ (|d - s| / s) * s := mul_le_mul_of_nonneg_left (norm_le_shell a p) (by positivity)
      _ = |s - d| := by field_simp; exact abs_sub_comm _ _
      _ ≤ _ := shell_difference a p q
  have bound := mul_le_mul_of_nonneg_left
    ((norm_add_le (((d - s) / s) • p) (p - q)).trans (add_le_add b le_rfl)) hc
  rw [← Real.norm_of_nonneg hc, ← norm_smul, ← iden, norm_smul, Real.norm_of_nonneg hd.le,
    Real.norm_of_nonneg hc] at bound
  change _ ≤ (2 * c / d) * _
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  nlinarith only [bound]

/-- The actual electric trajectory, on every prefix where its force is bounded,
lies this close to the unaccelerated relativistic launch chord. The estimate
integrates the linearly increasing impulse and retains its factor of one half. -/
theorem chord_deviation {a c F S : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (X P force : ℝ → Space)
    (xd : ∀ t ∈ Icc 0 S, HasDerivAt X (velocity c a (P t)) t)
    (pd : ∀ t ∈ Icc 0 S, HasDerivAt P (force t) t)
    (bound : ∀ t ∈ Ico 0 S, ‖force t‖ ≤ F) {s : ℝ} (ht : s ∈ Icc 0 S) :
    ‖X s - (X 0 + s • velocity c a (P 0))‖ ≤ (c * F / shell a (P 0)) * s ^ 2 := by
  let u := velocity c a (P 0)
  let y := fun t => X t - (X 0 + t • u)
  let K := c * F / shell a (P 0)
  have dy t (h : t ∈ Icc 0 S) : HasDerivAt y (velocity c a (P t) - u) t := by
    simpa [y] using! (xd t h).fun_sub (((hasDerivAt_id t).smul_const u).const_add (X 0))
  have impulse t (h : t ∈ Icc 0 S) : ‖P t - P 0‖ ≤ F * t := by
    simpa using norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs => (pd s hs).hasDerivWithinAt) bound t h
  have dd t : HasDerivAt (fun s : ℝ => K * s ^ 2) (2 * K * t) t := by
    convert ((hasDerivAt_id t).pow 2).const_mul K using 1 <;> simp; ring
  apply image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := y) (B := fun t => K * t ^ 2)
    (fun t h => (dy t h).continuousAt.continuousWithinAt)
    (fun t h => (dy t (Ico_subset_Icc_self h)).hasDerivWithinAt) (by simp [y]) dd _ ht
  intro t h
  have b := (velocity_increment ha hc (P t) (P 0)).trans (mul_le_mul_of_nonneg_left
    (impulse t (Ico_subset_Icc_self h)) (div_nonneg (by positivity) (shell_pos ha _).le))
  dsimp only [u, K]
  convert b using 1; ring

/-- The mean-value residual on a frozen characteristic between hot fuel and an
empty spatial endpoint. It is signed for the orientation from hot to cold. -/
theorem residual_sample {S : ℝ} (hS : 0 < S) (X P v force : ℝ → Space)
    (f : Space × Space → ℝ) (D : ℝ → (Space × Space) →L[ℝ] ℝ)
    (xd : ∀ s ∈ Icc 0 S, HasDerivAt X (v s) s)
    (pd : ∀ s ∈ Icc 0 S, HasDerivAt P (force s) s)
    (fd : ∀ s ∈ Icc 0 S, HasFDerivAt f (D s) (X s, P s))
    (cold : f (X S, P S) = 0) :
    ∃ s ∈ Ioo 0 S, D s (v s, force s) = -f (X 0, P 0) / S := by
  let g := fun s => f (X s, P s)
  have dg s (h : s ∈ Icc 0 S) : HasDerivAt g (D s (v s, force s)) s :=
    (fd s h).comp_hasDerivAt s ((xd s h).prodMk (pd s h))
  have sample := exists_hasDerivAt_eq_slope g (fun s => D s (v s, force s)) hS
    (fun t h => (dg t h).continuousAt.continuousWithinAt)
    (fun t h => dg t (Ioo_subset_Icc_self h))
  simpa [g, cold] using sample

/-- No zero-residual frozen solution can connect a positive hot value to that
cold endpoint. This argument concerns one species and fixed physical time. -/
theorem cannot_stay_even {S initial : ℝ} (hs : 0 < S) (hot : 0 < initial)
    {d : ℝ → ℝ} (sample : ∃ s ∈ Ioo 0 S, d s = -initial / S)
    (transport : ∀ s ∈ Ioo 0 S, d s = 0) : False := by
  obtain ⟨s, h, eq⟩ := sample
  have hn := div_neg_of_neg_of_pos (neg_lt_zero.mpr hot) hs
  linarith only [transport s h, eq, hn]

/-- A positive launch and an empty spatial ball are incompatible with vanishing
frozen transport. An angular aiming error can be included in the offset. -/
theorem rejects_cold_ball {a c F S radius offset : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hS : 0 < S) (X P force : ℝ → Space) (center : Space)
    (xd : ∀ t ∈ Icc 0 S, HasDerivAt X (velocity c a (P t)) t)
    (pd : ∀ t ∈ Icc 0 S, HasDerivAt P (force t) t)
    (bound : ∀ t ∈ Ico 0 S, ‖force t‖ ≤ F)
    (aim : dist (X 0 + S • velocity c a (P 0)) center ≤ offset)
    (clear : (c * F / shell a (P 0)) * S ^ 2 + offset < radius)
    (f : Space × Space → ℝ) (D : ℝ → (Space × Space) →L[ℝ] ℝ)
    (fd : ∀ s ∈ Icc 0 S, HasFDerivAt f (D s) (X s, P s))
    (hot : 0 < f (X 0, P 0)) (cold : ∀ x ∈ Metric.ball center radius, ∀ p, f (x, p) = 0)
    (transport : ∀ s ∈ Ioo 0 S, D s (velocity c a (P s), force s) = 0) : False := by
  have dev := chord_deviation ha hc X P force xd pd bound (right_mem_Icc.mpr hS.le)
  have ball : X S ∈ Metric.ball center radius := by
    apply lt_of_le_of_lt (dist_triangle (X S) (X 0 + S • velocity c a (P 0)) center)
    rw [dist_eq_norm (X S)]
    linarith only [dev, aim, clear]
  exact cannot_stay_even hS hot
    (residual_sample hS X P (fun t => velocity c a (P t)) force f D xd pd fd
      (cold (X S) ball (P S))) transport

/-- The concrete N-275 chord has length L and available radius 0.16 L.
A unit-direction error at most 0.08 still permits bounded electric deflection
when the launch momentum dominates the impulse by the displayed factor. -/
theorem shaped_cone_clearance {L c P F d δ : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hp : 0 < P) (hf : 0 ≤ F) (mass : d ≤ 1.5 * P)
    (imp : 20 * F * L ≤ c * P) (angle : δ ≤ 0.08) :
    F * L ^ 2 * d / (c * P ^ 2) + L * δ < 0.16 * L := by
  have h1 := mul_le_mul_of_nonneg_left mass (mul_nonneg hf (sq_nonneg L))
  have h2 := mul_le_mul_of_nonneg_right imp (mul_nonneg hL.le hp.le)
  have bound : F * L ^ 2 * d / (c * P ^ 2) ≤ 0.075 * L := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [h1, h2]
  have pointing := mul_le_mul_of_nonneg_left angle hL.le
  linarith only [bound, pointing, hL]

/-- All smooth cutoff profiles from one to zero on the N-275 transition have
a section with the stated outward signed odd derivative at a passive launch.
a is the positive hot spectral density and v the selected outward speed. -/
theorem passive_taper_rate {ell a v : ℝ} (he : 0 < ell)
    (w dw tp tm source : ℝ → ℝ) (start : w (0.70 * ell) = 1) (finish : w (0.75 * ell) = 0)
    (cont : ContinuousOn w (Icc (0.70 * ell) (0.75 * ell)))
    (der : ∀ r ∈ Ioo (0.70 * ell) (0.75 * ell), HasDerivAt w (dw r) r)
    (outward : ∀ r, tp r + a * v * dw r = source r)
    (inward : ∀ r, tm r - a * v * dw r = source r) :
    ∃ r ∈ Ioo (0.70 * ell) (0.75 * ell), (tp r - tm r) / 2 = 20 * a * v / ell := by
  obtain ⟨r, hr, h⟩ := exists_hasDerivAt_eq_slope w dw (by linarith only [he]) cont der
  rw [start, finish] at h
  have hw : dw r = -20 / ell := by rw [h]; field_simp; ring
  have p := outward r
  have m := inward r
  rw [hw] at p m
  refine ⟨r, hr, ?_⟩
  calc
    _ = -(a * v * (-20 / ell)) := by linarith only [p, m]
    _ = _ := by ring

/-- At fixed physical time, high launch momentum approaches the light-speed
endpoint with a quantitative error. The force may include the magnetic term on
a true Lorentz flight. The vector e may also be the backward shooting direction. -/
theorem light_endpoint {a c F T u : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hF : 0 ≤ F)
    (hT : 0 ≤ T) (hu : 0 < u) (e : Space) (he : ‖e‖ = 1) (X P force : ℝ → Space)
    (launch : P 0 = u • e) (xd : ∀ t ∈ Icc 0 T, HasDerivAt X (velocity c a (P t)) t)
    (pd : ∀ t ∈ Icc 0 T, HasDerivAt P (force t) t) (bounded : ∀ t ∈ Ico 0 T, ‖force t‖ ≤ F) :
    ‖X T - (X 0 + (c * T) • e)‖ ≤ c * T * (F * T + a) / u := by
  let d := shell a (P 0)
  have hd : 0 < d := shell_pos ha _
  have hp : ‖P 0‖ = u := by rw [launch, norm_smul, Real.norm_of_nonneg hu.le, he, mul_one]
  have low : u ≤ d := hp ▸ norm_le_shell a (P 0)
  have hi : d ≤ u + a := by
    dsimp [d, shell]
    rw [hp]
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith only [mul_nonneg hu.le ha.le]⟩
  let W := X 0 + T • velocity c a (P 0)
  let Y := X 0 + (c * T) • e
  have ds : W - Y = (T * c * (u - d) / d) • e := by
    dsimp only [W, Y, velocity]
    change (X 0 + T • ((c / d) • P 0)) - (X 0 + (c * T) • e) = _
    rw [launch, add_sub_add_left_eq_sub, smul_smul, smul_smul, ← sub_smul]
    congr 1
    field_simp
  have lag : ‖W - Y‖ ≤ T * c * a / d := by
    rw [ds, norm_smul, Real.norm_eq_abs, he, mul_one, abs_div, abs_mul, abs_mul,
      abs_of_nonneg hT, abs_of_nonneg hc, abs_of_nonpos (sub_nonpos.mpr low), abs_of_pos hd]
    apply div_le_div_of_nonneg_right _ hd.le
    exact mul_le_mul_of_nonneg_left (by linarith only [hi]) (mul_nonneg hT hc)
  have b := chord_deviation ha hc X P force xd pd bounded (right_mem_Icc.mpr hT)
  change ‖X T - W‖ ≤ c * F / d * T ^ 2 at b
  calc
    _ ≤ ‖X T - W‖ + ‖W - Y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ c * F / d * T ^ 2 + T * c * a / d := add_le_add b lag
    _ = c * T * (F * T + a) / d := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hu low

/-- A true particle path with nonnegative gain and bounded multiplicative loss
retains a positive part of its initial density, with no parity assumption. -/
theorem characteristic_survival {f df : ℝ → ℝ} {T Λ : ℝ}
    (cont : ContinuousOn f (Icc 0 T)) (der : ∀ t ∈ Ioo 0 T, HasDerivAt f (df t) t)
    (source : ∀ t ∈ Ioo 0 T, -Λ * f t ≤ df t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    f 0 * Real.exp (-Λ * t) ≤ f t := by
  have cmp := Stability.TiltedWallPulse.energy_comparison (F := fun s => -f s)
    (dF := fun s => -df s) (k := -Λ) cont.neg (fun s h => (der s h).neg)
    (fun s h => by linarith only [source s h]) ht
  linarith only [cmp]

/-- Combine the number-conservation outer cone with the lower bound from open
hot radius neighborhoods. The equality is a supremum and needs no carrier at
the light front. Radii and the light displacement are in physical metres. -/
theorem support_supremum {initial reached : Set ℝ} (hi : initial.Nonempty) {step : ℝ}
    (outer : ∀ r ∈ reached, r ≤ sSup initial + step)
    (shoot : ∀ r ∈ initial, r + step ∈ reached) :
    sSup reached = sSup initial + step := by
  obtain ⟨r, hr⟩ := hi
  have someReach : reached.Nonempty := ⟨r + step, shoot r hr⟩
  have bounded : BddAbove reached := ⟨sSup initial + step, fun _ h => outer _ h⟩
  apply le_antisymm (csSup_le someReach (fun _ h => outer _ h))
  have hInit : sSup initial ≤ sSup reached - step := csSup_le ⟨r, hr⟩ (by
    intro x hx
    exact le_sub_iff_add_le.mpr (le_csSup bounded (shoot x hx)))
  linarith only [hInit]

/-- Integrate actual particle conservation on the exterior of a fixed initial
support torus. F is signed outward flux across that torus, L counts exterior
fusion losses, and the material trace has zero tritium flux. -/
theorem cumulative_outward_flux {s t : ℝ} (st : s ≤ t) (stock F L : ℝ → ℝ)
    (hF : IntervalIntegrable F MeasureTheory.volume s t)
    (hL : IntervalIntegrable L MeasureTheory.volume s t)
    (rate : ∀ z ∈ uIcc s t, HasDerivAt stock (F z - L z) z)
    (loss : ∀ z ∈ Icc s t, 0 ≤ L z) (empty : stock s = 0) (filled : 0 < stock t) :
    (∫ z in s..t, F z) = stock t + ∫ z in s..t, L z ∧ 0 < ∫ z in s..t, F z := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt rate (hF.sub hL)
  rw [intervalIntegral.integral_sub hF hL, empty, sub_zero] at h
  have nonneg := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) st loss
  exact ⟨by linarith only [h], by linarith only [h, nonneg, filled]⟩

end PlasmaLean.Kinetic.EvenFuelTransport
