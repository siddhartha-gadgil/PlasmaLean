/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.WarpedPressureStability
public import PlasmaLean.Design.ConcentricPressureBand
import Mathlib.Tactic

/-! # Two compact magnetic-work tests at pressure-matched ignition

The geometry of the twice-differentiated kinetic pressure and its axisymmetric
comparison is derived in the companion manuscript. The integral results here
eliminate the toroidal work and bound the poloidal quadratic work. The two
tests then price a putative independent static fit without time regularity
of its magnetic field or radial derivative bounds on its magnetic periods.
-/

public section
noncomputable section
namespace PlasmaLean.Design.IsobaricPressureResponse

open MeasureTheory Filter
open scoped RealInnerProductSpace

section GroupAverage

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem pair_le (T : H →L[ℝ] H) (x y : H) :
    |⟪x, T y⟫| ≤ ‖T‖ * (‖x‖ * ‖y‖) := by
  calc
    _ ≤ ‖x‖ * ‖T y‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖T‖ * ‖y‖) := mul_le_mul_of_nonneg_left (T.le_opNorm y) (norm_nonneg _)
    _ = _ := by ring

/-- The group average of the Hodge correction has quadratic size when
the metric change has a quadratically small invariant-to-invariant block.
The argument tests the weak equation against the averaged exact form. -/
theorem averaged_hodge (T P : H →L[ℝ] H) (u v : H) {a a₂ : ℝ}
    (ha : 0 ≤ a) (ha₂ : 0 ≤ a₂) (op : ‖T‖ ≤ a)
    (dist : ‖u - v‖ ≤ a * ‖u‖) (size : ‖v‖ ≤ ‖u‖)
    (weakEq : ‖P (u - v)‖ ^ 2 = ⟪P (u - v), T u⟫)
    (block : |⟪P (u - v), T v⟫| ≤ a₂ * (‖P (u - v)‖ * ‖v‖)) :
    ‖P (u - v)‖ ≤ (a₂ + a ^ 2) * ‖u‖ := by
  let z := P (u - v)
  have h₁ : |⟪z, T (u - v)⟫| ≤ a * (‖z‖ * (a * ‖u‖)) :=
    (pair_le T z (u - v)).trans (mul_le_mul op
      (mul_le_mul_of_nonneg_left dist (norm_nonneg z)) (by positivity) ha)
  have h₂ : |⟪z, T v⟫| ≤ a₂ * (‖z‖ * ‖u‖) := block.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left size (norm_nonneg z)) ha₂)
  have h₃ : ‖z‖ ^ 2 = ⟪z, T (u - v)⟫ + ⟪z, T v⟫ := by
    rw [map_sub, inner_sub_right, sub_add_cancel]
    exact weakEq
  change ‖z‖ ≤ _
  rcases eq_or_lt_of_le (norm_nonneg z) with h | h
  · rw [← h]
    positivity
  · apply (mul_le_mul_iff_right₀ h).mp
    nlinarith only [h₃, (abs_le.mp h₁).2, (abs_le.mp h₂).2]

/-- Quadratic weak-stress comparison after averaging. Here `a` is the
size of the full Hodge perturbation, `p` its invariant part, `b` the full
stress change and `b₂` the invariant-to-invariant stress change. -/
theorem averaged_stress (S Q P : H →L[ℝ] H) (u v : H) {a p b b₂ : ℝ}
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hb : 0 ≤ b) (hb₂ : 0 ≤ b₂)
    (dist : ‖u - v‖ ≤ a * ‖u‖) (size : ‖v‖ ≤ ‖u‖) (average : ‖P (u - v)‖ ≤ p * ‖u‖)
    (full : ‖S - Q‖ ≤ b) (block : |⟪v, (S - Q) v⟫| ≤ b₂ * (‖v‖ * ‖v‖))
    (invariant : ⟪u - v, Q v⟫ = ⟪P (u - v), Q v⟫)
    (symm : ∀ x y : H, ⟪x, S y⟫ = ⟪y, S x⟫) :
    |⟪u, S u⟫ - ⟪v, Q v⟫| ≤
      (b₂ + 2 * a * b + 2 * ‖Q‖ * p + ‖S‖ * a ^ 2) * ‖u‖ ^ 2 := by
  let z := u - v
  have h₁ := block.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul size size (norm_nonneg v) (norm_nonneg u)) hb₂)
  have h₂ : |⟪z, (S - Q) v⟫| ≤ b * ((a * ‖u‖) * ‖u‖) :=
    (pair_le (S - Q) z v).trans (mul_le_mul full
      (mul_le_mul dist size (norm_nonneg v) (by positivity)) (by positivity) hb)
  have h₃ : |⟪z, Q v⟫| ≤ ‖Q‖ * ((p * ‖u‖) * ‖u‖) := by
    rw [show ⟪z, Q v⟫ = ⟪P z, Q v⟫ from invariant]
    exact (pair_le Q (P z) v).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul average size (norm_nonneg v) (by positivity)) (norm_nonneg _))
  have h₄ := (pair_le S z z).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul dist dist (norm_nonneg z) (by positivity)) (norm_nonneg S))
  have id₀ : ⟪u, S u⟫ - ⟪v, Q v⟫ =
      ⟪v, (S - Q) v⟫ + 2 * ⟪z, (S - Q) v⟫ + 2 * ⟪z, Q v⟫ + ⟪z, S z⟫ := by
    have hu : u = z + v := (sub_add_cancel u v).symm
    rw [hu, map_add, inner_add_left, inner_add_right, inner_add_right, symm v z]
    simp only [sub_apply, inner_sub_right]
    ring
  rw [id₀, abs_le]
  constructor
  · linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).1, (abs_le.mp h₃).1,
      (abs_le.mp h₄).1]
  · linarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).2, (abs_le.mp h₃).2,
      (abs_le.mp h₄).2]

end GroupAverage

/-- A rotation-invariant second velocity moment paired with a spatial
Hessian sees only the Laplacian. -/
theorem isotropic_streaming {D : ℝ} (H V : Fin 3 → Fin 3 → ℝ)
    (radial : ∀ i j, V i j = if i = j then D else 0) :
    (∑ i, ∑ j, H i j * V i j) = D * ∑ i, H i i := by
  simp [radial, mul_ite, Finset.mul_sum, mul_comm]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Subtract the mean in the actual toroidal work weight. On each leaf
this kills every multiplier depending only on the radial label. -/
theorem centered_toroidal_work (k w : X → ℝ) (B : ℝ)
    (hk : Integrable (fun x => k x * w x) μ) (hw : Integrable w μ)
    (hw₀ : (∫ x, w x ∂μ) ≠ 0) :
    (∫ x, B * ((k x - (∫ y, k y * w y ∂μ) / (∫ y, w y ∂μ)) * w x) ∂μ) = 0 := by
  simp_rw [sub_mul]
  rw [integral_const_mul, integral_sub hk (hw.const_mul _), integral_const_mul,
    div_mul_cancel₀ _ hw₀, sub_self, mul_zero]

/-- If the perturbed poloidal work multiplier falls by at most `δ * h`,
the loss can be priced using the squared amplitude on just that support. -/
theorem local_work_comparison (q q₀ h c : X → ℝ) (δ : ℝ)
    (hq : Integrable (fun s => q s * c s ^ 2) μ)
    (h₀ : Integrable (fun s => q₀ s * c s ^ 2) μ)
    (hh : Integrable (fun s => h s * c s ^ 2) μ)
    (change : ∀ᵐ s ∂μ, q₀ s - δ * h s ≤ q s) :
    (∫ s, q₀ s * c s ^ 2 ∂μ) - δ * (∫ s, h s * c s ^ 2 ∂μ) ≤
      ∫ s, q s * c s ^ 2 ∂μ := by
  rw [← integral_const_mul, ← integral_sub h₀ (hh.const_mul _)]
  apply integral_mono_ae (h₀.sub (hh.const_mul _)) hq
  filter_upwards [change] with s hs
  change q₀ s * c s ^ 2 - δ * (h s * c s ^ 2) ≤ q s * c s ^ 2
  nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (c s))]

/-- Coercivity on an interior band with cutoff, using any nonnegative
reference multiplier that dominates that cutoff. -/
theorem round_inner_coercivity (q₀ h c : X → ℝ) (κ : ℝ)
    (hq : Integrable (fun s => q₀ s * c s ^ 2) μ)
    (hh : Integrable (fun s => h s * c s ^ 2) μ)
    (pos : ∀ᵐ s ∂μ, κ * h s ≤ q₀ s) :
    κ * (∫ s, h s * c s ^ 2 ∂μ) ≤ ∫ s, q₀ s * c s ^ 2 ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae (hh.const_mul _) hq
  filter_upwards [pos] with s hs
  nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (c s))]

/-- The broad test controls the poloidal mass `z` needed on the narrow
test's support. Both compare the same fitted equilibrium, of energy `K`.
All weak works are in the squared-field normalization. -/
theorem nested_work_budget {m t κ z K A B C E D ρ : ℝ}
    (ht : 0 ≤ t) (hκ : 0 < κ) (hC : 0 ≤ C)
    (broad : κ * z ≤ (A + B * K) * t + ρ * K)
    (narrow : m * t ≤ E * t ^ 2 + C * t * z + D * ρ * K) :
    m * t ≤ E * t ^ 2 + C * t *
      (((A + B * K) * t + ρ * K) / κ) + D * ρ * K := by
  have hz : z ≤ ((A + B * K) * t + ρ * K) / κ :=
    (le_div_iff₀ hκ).mpr (by simpa [mul_comm z κ] using broad)
  linarith only [narrow, mul_le_mul_of_nonneg_left hz (mul_nonneg hC ht)]

/-- With second-order graph accuracy, the costs reduce to a constant
plus the actual squared-field integral, multiplied by time squared. -/
theorem quadratic_work_budget {m t κ z K A B C E D G ρ : ℝ}
    (ht : 0 < t) (short : t ≤ 1) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hG : 0 ≤ G)
    (graph : ρ ≤ G * t ^ 2)
    (broad : κ * z ≤ (A + B * K) * t + ρ * K)
    (narrow : m * t ≤ E * t ^ 2 + C * t * z + D * ρ * K) :
    m ≤ t * ((E + C * A / κ) + (C * (B + G) / κ + D * G) * K) := by
  have ht₂ : t ^ 2 ≤ t := by nlinarith only [mul_le_mul_of_nonneg_left short ht.le]
  have g₁ : ρ * K ≤ G * t * K :=
    mul_le_mul_of_nonneg_right (graph.trans (mul_le_mul_of_nonneg_left ht₂ hG)) hK
  have hb : z ≤ ((A + (B + G) * K) * t) / κ := by
    apply (le_div_iff₀ hκ).mpr
    linarith only [broad, g₁]
  have g₂ : D * ρ * K ≤ D * (G * t ^ 2) * K :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left graph hD) hK
  apply (mul_le_mul_iff_left₀ ht).mp
  calc
    m * t ≤ E * t ^ 2 + C * t * z + D * ρ * K := narrow
    _ ≤ E * t ^ 2 + C * t * (((A + (B + G) * K) * t) / κ) + D * (G * t ^ 2) * K := by
      linarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg hC ht.le), g₂]
    _ = _ := by ring

/-- A positive margin at the fitted time costs an inverse-time squared-field
integral whenever the measured-energy coefficient is strictly positive. -/
theorem inverse_time_energy {m t A B K : ℝ} (ht : 0 < t) (hB : 0 < B)
    (budget : m ≤ t * (A + B * K)) : (m / t - A) / B ≤ K := by
  apply (div_le_iff₀ hB).mpr
  have h := (div_le_iff₀ ht).mpr (by simpa [mul_comm t] using budget)
  linarith only [h]

/-- A fixed physical energy cap fails on every sufficiently short positive
time, with no continuity hypothesis on the proposed magnetic fits. -/
theorem bounded_fit_excluded {m t A B K Kmax : ℝ} (ht : 0 ≤ t)
    (hB : 0 ≤ B) (cap : K ≤ Kmax) (small : t * (A + B * Kmax) < m) :
    ¬ m ≤ t * (A + B * K) := by
  exact not_le.mpr (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left cap hB) A) ht)
    small)

/-- A magnetic-energy cap requires a finite geometric distortion of the
normalized ignition profile. The squared error in physical pressure is at
least of order time cubed. -/
theorem profile_error_floor {m t d K A B : ℝ} (ht : 0 ≤ t)
    (small : A * d ≤ m / 2) (budget : m * t ≤ A * t * d + B * d ^ 2 * K) :
    m * t ^ 3 ≤ 2 * B * K * (t * d) ^ 2 := by
  have h := mul_le_mul_of_nonneg_right small ht
  have h' : m * t ≤ 2 * B * d ^ 2 * K := by linarith only [h, budget]
  nlinarith only [mul_le_mul_of_nonneg_right h' (sq_nonneg t)]

/-- The four quarter-turns of a circle cancel both round magnetic terms
for the second harmonic. Their cubic pressure term has a definite sign,
so the orientation of the narrow test can be chosen for either slope. -/
theorem quarter_turn_work (R r x y : ℝ) :
    let h := x ^ 2 - y ^ 2
    (h + h - h - h = 0) ∧
    (((R + r * x) + (R - r * x) - (R + r * y) - (R - r * y)) * h = 0) ∧
    (((R + r * x) ^ 3 + (R - r * x) ^ 3 - (R + r * y) ^ 3 - (R - r * y) ^ 3) * h =
      6 * R * r ^ 2 * h ^ 2) := by
  dsimp
  exact ⟨by ring, by ring, by ring⟩

open Set
open scoped Topology

/-- Two radii inside a band of complete tori give different readings.
Interior variation is detected even for equal plateau readings. -/
@[expose] def VariesOn (P : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ x ∈ Ioo a b, ∃ y ∈ Ioo a b, P x ≠ P y

/-- Constancy and variation concern only the interior comparison band. -/
theorem no_variation_iff (P : ℝ → ℝ) (a b : ℝ) :
    ¬ VariesOn P a b ↔ ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, P x = P y := by
  simp [VariesOn]

/-- Unequal hot and cold plateau readings imply strictly interior
variation, so neither plateau endpoint must itself be a regular leaf. -/
theorem varies_of_endpoints (P : ℝ → ℝ) {a b : ℝ} (order : a < b)
    (cont : ContinuousOn P (Icc a b)) (endpoints : P a ≠ P b) : VariesOn P a b := by
  by_contra h
  obtain ⟨x, hx, hx'⟩ := exists_between order
  have eq₀ : EqOn P (fun _ => P x) (Ioo a b) :=
    fun _ hy => (no_variation_iff P a b).mp h _ hy x ⟨hx, hx'⟩
  have eq₁ := eq₀.of_subset_closure cont continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo order.ne])
  exact endpoints ((eq₁ ⟨le_rfl, order.le⟩).trans (eq₁ ⟨order.le, le_rfl⟩).symm)

/-- A smooth radial profile which varies anywhere in the observed band
has an interior regular leaf and an entire neighborhood of regular leaves. -/
theorem active_band (P : ℝ → ℝ) {a b : ℝ} (sm : ContDiffOn ℝ 1 P (Ioo a b))
    (vary : VariesOn P a b) :
    ∃ r ∈ Ioo a b, deriv P r ≠ 0 ∧ ∀ᶠ s in 𝓝 r, deriv P s ≠ 0 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := vary
  have find (u v : ℝ) (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) (lt : u < v)
      (unequal : P u ≠ P v) : ∃ r ∈ Ioo a b, deriv P r ≠ 0 := by
    have sub : Icc u v ⊆ Ioo a b := fun _ hz =>
      ⟨hu.1.trans_le hz.1, hz.2.trans_lt hv.2⟩
    obtain ⟨r, hr, d⟩ := exists_deriv_eq_slope P lt (sm.continuousOn.mono sub)
      ((sm.differentiableOn (by norm_num)).mono (Ioo_subset_Icc_self.trans sub))
    exact ⟨r, sub ⟨hr.1.le, hr.2.le⟩, d ▸
      div_ne_zero (sub_ne_zero.mpr unequal.symm) (sub_ne_zero.mpr lt.ne')⟩
  obtain ⟨r, hr, hd⟩ : ∃ r ∈ Ioo a b, deriv P r ≠ 0 := by
    rcases lt_or_gt_of_ne (fun h => hxy (congrArg P h)) with h | h
    · exact find x y hx hy h hxy
    · exact find y x hy hx h hxy.symm
  exact ⟨r, hr, hd, ((sm.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).continuousAt
    (isOpen_Ioo.mem_nhds hr)).eventually_ne hd⟩

/-- A static field cannot hold any nonconstant launch pressure on the
original shell, for any interior source and any field outside the shell. -/
theorem no_varying_launch (P : ℝ → ℝ) {ℓ R μ : ℝ} (size : 0 < ℓ)
    (major : 0.75 * ℓ < R) (permeability : 0 < μ)
    (sm : ContDiffOn ℝ 1 P (Ioo (0.70 * ℓ) (0.75 * ℓ)))
    (vary : VariesOn P (0.70 * ℓ) (0.75 * ℓ)) :
    ¬ Nonempty (ConcentricPressureBand.RoundBandData P ℓ R μ) := by
  rintro ⟨d⟩
  obtain ⟨r, hr, active, near⟩ := active_band P sm vary
  apply ConcentricPressureBand.no_regular_band d.field d.point
    (lt_trans (by positivity) hr.1) (hr.2.trans major) permeability active _
    (d.radial r hr) (d.balance r hr active)
  filter_upwards [isOpen_Ioo.mem_nhds hr, near] with v hv h
  exact d.leaves v hv h

/-- The three physical force readings on any interior band of complete
concentric tori. The slope and intercept can vary with the leaf. -/
@[expose] def RoundForceReadings (P : ℝ → ℝ) (a b R μ : ℝ) : Prop :=
  ∀ r ∈ Ioo a b, deriv P r ≠ 0 → ∃ slope intercept : ℝ,
    μ * deriv P r * (R - r) ^ 3 = slope * (R - r) + intercept ∧
    μ * deriv P r * R ^ 3 = slope * R + intercept ∧
    μ * deriv P r * (R + r) ^ 3 = slope * (R + r) + intercept

/-- The static normal-force test on an arbitrary complete interior band.
This needs no derivative or pressure data outside that band. -/
theorem no_varying_round_readings (P : ℝ → ℝ) {a b R μ : ℝ}
    (radius : 0 ≤ a) (major : b ≤ R) (permeability : 0 < μ)
    (smooth : ContDiffOn ℝ 1 P (Ioo a b)) (vary : VariesOn P a b) :
    ¬ RoundForceReadings P a b R μ := by
  intro obs
  obtain ⟨r, hr, active, _⟩ := active_band _ smooth vary
  obtain ⟨_, _, hi, ht, ho⟩ := obs r hr active
  have pos := radius.trans_lt hr.1
  exact (mul_ne_zero permeability.ne' active)
    (ConcentricPressureBand.three_radii (pos.trans_le (hr.2.le.trans major)) pos hi ht ho)

/-- Measured two-test inequalities on one common initial prefix of the
realized pressure history. The candidate magnetic fits may be independent
at different times. Each has the declared actual energy cap. -/
structure IgnitionWorkMeasurements (T : ℝ) where
  /-- Length of validity of the pressure expansion. -/
  validTime : ℝ
  /-- The cutoff testing the oriented source has work \`-margin*t + O(t²)\`. -/
  margin : ℝ
  /-- Uniform actual squared-field integral allowed on the shell. -/
  cap : ℝ
  /-- Local bounds for the broad and narrow weak tests in fixed units. -/
  κ : ℝ
  A : ℝ
  B : ℝ
  C : ℝ
  D : ℝ
  E : ℝ
  G : ℝ
  /-- Poloidal mass, actual energy and comparison error for each fit. -/
  mass : ℝ → ℝ
  energy : ℝ → ℝ
  error : ℝ → ℝ
  prefix_pos : 0 < validTime
  margin_pos : 0 < margin
  cap_nonneg : 0 ≤ cap
  bounds : 0 < κ ∧ 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ B ∧ 0 ≤ G
  observations : ∀ t ∈ Ioc 0 (min T validTime), t ≤ 1 →
    0 ≤ energy t ∧ energy t ≤ cap ∧ error t ≤ G * t ^ 2 ∧
    κ * mass t ≤ (A + B * energy t) * t + error t * energy t ∧
    margin * t ≤ E * t ^ 2 + C * t * mass t + D * error t * energy t

/-- No strictly positive pulse can supply bounded independent fields
obeying both weak-work measurements up to every sufficiently early time. -/
theorem no_ignition_measurements {T : ℝ} (duration : 0 < T) :
    ¬ Nonempty (IgnitionWorkMeasurements T) := by
  rintro ⟨w⟩
  obtain ⟨hκ, hC, hD, hB, hG⟩ := w.bounds
  let C₁ := w.E + w.C * w.A / w.κ
  let C₂ := w.C * (w.B + w.G) / w.κ + w.D * w.G
  have pos₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  let denom := 1 + |C₁ + C₂ * w.cap|
  have hp : 0 < denom := by dsimp [denom]; positivity
  let t := min (min T w.validTime) (min 1 (w.margin / (2 * denom)))
  have ht : 0 < t := lt_min (lt_min duration w.prefix_pos)
    (lt_min zero_lt_one (div_pos w.margin_pos (by positivity)))
  have h1 : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨he, cap, graph, broad, narrow⟩ :=
    w.observations t ⟨ht, min_le_left _ _⟩ h1
  have need : w.margin ≤ t * (C₁ + C₂ * w.energy t) :=
    quadratic_work_budget ht h1 hκ hC hD he hG graph broad narrow
  have limit : t ≤ w.margin / (2 * denom) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have upper := (le_div_iff₀ (by positivity : 0 < 2 * denom)).mp limit
  have cost : t * (C₁ + C₂ * w.cap) ≤ t * denom := by
    apply mul_le_mul_of_nonneg_left _ ht.le
    dsimp [denom]
    linarith only [le_abs_self (C₁ + C₂ * w.cap)]
  exact bounded_fit_excluded ht.le pos₂ cap (by linarith only [upper, cost, w.margin_pos]) need

/-- A whole family of radial kinetic preparations is excluded at an
admitted operating point when its realized pressure either varies initially
or first has a varying radial production rate. Both tests use the same
design witness and realized pulse history required by the design contract. -/
theorem no_radial_family_robust_design {D Θ W : Type*} (c : Bridge.DesignContracts D Θ W)
    (spec : D → Θ → Contract.PulseSpec)
    (kinetics : ∀ d θ, W → Contract.PulseKinetics (spec d θ).duration)
    (realizes : ∀ d θ, W → Contract.PulseHistory (spec d θ).duration → Prop)
    (d : D) (U : Set Θ) {θ : Θ} (admissible : θ ∈ U)
    (P S : W → Contract.PulseHistory (spec d θ).duration → ℝ → ℝ)
    {a b R μ : ℝ} (radius : 0 ≤ a) (major : b ≤ R) (permeability : 0 < μ)
    (readout : ∀ w h, realizes d θ w h → Contract.FinitePulsePerformance (spec d θ) h →
      ContDiffOn ℝ 1 (P w h) (Ioo a b) ∧
      (¬ VariesOn (P w h) a b → ContDiffOn ℝ 1 (S w h) (Ioo a b) ∧ VariesOn (S w h) a b))
    (launch : ∀ w h, c.equilibrium d θ w → realizes d θ w h →
      RoundForceReadings (P w h) a b R μ)
    (reacting : ∀ w h, c.equilibrium d θ w → realizes d θ w h →
      ¬ VariesOn (P w h) a b →
      ∀ r ∈ Ioo a b, deriv (S w h) r ≠ 0 →
        Nonempty (IgnitionWorkMeasurements (spec d θ).duration)) :
    ¬ Bridge.RobustDesign (c.withFinitePulse spec kinetics realizes) d U := by
  intro robust
  obtain ⟨w, h, eqn, _, real, _, met, _⟩ :=
    (Bridge.DesignContracts.robust_withFinitePulse_iff c spec kinetics realizes d U).mp
      robust θ admissible
  obtain ⟨sm, rates⟩ := readout w h real met
  by_cases varies : VariesOn (P w h) a b
  · exact no_varying_round_readings _ radius major permeability sm varies (launch w h eqn real)
  · obtain ⟨sr, sv⟩ := rates varies
    obtain ⟨r, hr, active, _⟩ := active_band _ sr sv
    exact no_ignition_measurements (spec d θ).duration_pos
      (reacting w h eqn real varies r hr active)

end PlasmaLean.Design.IsobaricPressureResponse
