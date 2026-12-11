/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.GlancingPitchRigidity
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Pitch jets and meridian holonomy at a kinetic launch

The N-375 argument uses distinct particle speeds only in their own spacetime
characteristics. Analytic continuation compares launch jets on a physical
open momentum band. A separate round-cylinder limit tests the grazing value
of a fixed angular law that depends on wall position through the normal.
-/

public section
noncomputable section
namespace PlasmaLean.Design.GrazingLaunchHolonomy
open Set Filter
open scoped Topology

/-- The first change of tangent direction equals the normal acceleration
of a surface geodesic. Subtract incoming and outgoing normal momenta from
the Lorentz direction increment, to first order in arclength. -/
theorem return_direction (curvature lorentz : ℝ) :
    lorentz - (curvature + lorentz) = -curvature := by ring

/-- Differentiate the normalized return equality at zero pitch. The
first-order displacement of the phase point, including its azimuth, acts
on the jet as 2D/a. Any remaining normalized error has zero derivative. -/
theorem return_jet {m : ℕ} {a b D : ℝ} (ha : a ≠ 0)
    {H ratio : ℝ → ℝ} (normalization : ratio 0 = 1)
    (transport : HasDerivAt H (2 * D / a) 0)
    (pitch : HasDerivAt ratio (2 * b / (3 * a ^ 2)) 0)
    (invariant : HasDerivAt (fun u => H u * ratio u ^ m) 0 0) :
    3 * a * D + (m : ℝ) * b * H 0 = 0 := by
  have slope := (transport.mul (pitch.pow m)).unique invariant
  simp [normalization] at slope
  field_simp [ha] at slope
  linear_combination slope / 2

/-- Clearing the sampled rigidity g is allowed only where the transverse
field b is nonzero. The result no longer divides by b. -/
theorem transverse_numerator (k b dk db : ℝ) (nonzero : b ≠ 0) :
    b * (dk + (-k / b) * db) = b * dk - k * db := by field_simp; ring

/-- At the guide-aligned direction the transverse factor itself vanishes.
The two remaining nonzero geometric factors witness transversality elsewhere. -/
theorem transverse_witness {k db dk : ℝ} (normal : k ≠ 0) (derivative : db ≠ 0) :
    (0 : ℝ) * dk - k * db ≠ 0 := by simpa using mul_ne_zero normal derivative

/-- Variation of the pitch coefficient through a positive-acceleration
patch gives zero at a transverse endpoint independently of its time slope. -/
theorem transverse_jet (m : ℕ) (order : 0 < m) {a da D h : ℝ} (node : a = 0)
    (crosses : da ≠ 0) (equation : 3 * a * D + (m : ℝ) * da * h = 0) : h = 0 := by
  simpa [node, Nat.ne_of_gt order, crosses] using equation

/-- A nontrivial analytic factor cannot vanish everywhere on a nonempty
open set. Used on the connected Euclidean cover of the unit tangent bundle. -/
theorem witness_in_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (analytic : AnalyticOnNhd ℝ f univ) (witness : ∃ x, f x ≠ 0)
    {U : Set E} (op : IsOpen U) (inh : U.Nonempty) : ∃ x ∈ U, f x ≠ 0 := by
  by_contra! allZero
  obtain ⟨a, ha⟩ := inh
  have near : ∀ᶠ x in 𝓝 a, f x = 0 := by
    filter_upwards [op.mem_nhds ha] with x hx
    exact allZero x hx
  obtain ⟨x, hx⟩ := witness
  exact hx (analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ a) near (mem_univ x))

/-- The radial band gives U, not all directions on any single shell.
Only launch data need analyticity; the sampled jet vanishes on U where
the geometric numerator is nonzero. -/
theorem sampled_analytic_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h F : E → ℝ) (jet : AnalyticOnNhd ℝ h univ) (geom : AnalyticOnNhd ℝ F univ)
    (witness : ∃ x, F x ≠ 0) {U : Set E} (op : IsOpen U) (inh : U.Nonempty)
    (sampled : ∀ x ∈ U, F x ≠ 0 → h x = 0) : ∀ x, h x = 0 := by
  obtain ⟨a, member, nonzero⟩ := witness_in_open F geom witness op inh
  have continuous := (geom a (mem_univ a)).continuousAt
  have near : ∀ᶠ x in 𝓝 a, h x = 0 := by
    filter_upwards [op.mem_nhds member, continuous.eventually_ne nonzero] with x hx hF
    exact sampled x hx hF
  exact fun x => jet.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ a) near (mem_univ x)

/-- Along an arclength-parametrized spacetime geodesic the integer
weight h³ a^m avoids fractional derivatives at the ends of the arc. -/
theorem weighted_jet_derivative {h a : ℝ → ℝ} {x H A : ℝ} (k : ℕ)
    (dh : HasDerivAt h H x) (da : HasDerivAt a A x)
    (eqn : 3 * a x * H + ((k + 1 : ℕ) : ℝ) * A * h x = 0) :
    HasDerivAt (fun s => h s ^ 3 * a s ^ (k + 1)) 0 x := by
  convert (dh.pow 3).mul (da.pow (k + 1)) using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    Pi.pow_apply]
  rw [pow_succ (a x)]
  push_cast at eqn
  linear_combination -(h x ^ 2 * a x ^ k) * eqn

/-- Propagation from launch or first encounter with zero acceleration.
The differential equation is needed only on the intervening open arc. -/
theorem positive_arc {h a : ℝ → ℝ} {start finish : ℝ} (k : ℕ)
    (ordered : start < finish) (hh : ContinuousOn h (Icc start finish))
    (ha : ContinuousOn a (Icc start finish))
    (deriv : ∀ x ∈ Ioo start finish,
      HasDerivAt (fun s => h s ^ 3 * a s ^ (k + 1)) 0 x)
    (origin : h start = 0 ∨ a start = 0) (positive : 0 < a finish) : h finish = 0 := by
  let G := fun s => h s ^ 3 * a s ^ (k + 1)
  have cont : ContinuousOn G (Icc start finish) := (hh.pow 3).mul (ha.pow _)
  have diff : DifferentiableOn ℝ G (Ioo start finish) :=
    fun x hx => (deriv x hx).differentiableAt.differentiableWithinAt
  obtain ⟨x, hx, slope⟩ := exists_deriv_eq_slope G ordered cont diff
  have zero : G start = 0 := by rcases origin with h₀ | a₀ <;> simp [G, *]
  rw [(deriv x hx).deriv, zero, sub_zero] at slope
  have last : G finish = 0 :=
    (div_eq_zero_iff.mp slope.symm).resolve_right (sub_ne_zero.mpr ordered.ne')
  simpa [G, positive.ne'] using last

/-- At each order, compare physically distinct shells only at launch.
Propagation over positive arcs occurs independently for each shell. -/
theorem shellwise_induction (launch live : ℕ → Prop) (base : launch 0 ∧ live 0)
    (sampled : ∀ m, 0 < m → (∀ j < m, live j) → launch m)
    (propagated : ∀ m, 0 < m → (∀ j < m, live j) → launch m → live m) :
    ∀ m, launch m ∧ live m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m previous =>
    rcases Nat.eq_zero_or_pos m with rfl | positive
    · exact base
    · have lower : ∀ j < m, live j := fun j hj => (previous j hj).2
      have first := sampled m positive lower
      exact ⟨first, propagated m positive lower first⟩

/-- The circle-cylinder resonance projects exactly onto the meridian
derivative. The axial and meridian derivatives refer to the parallel
frame; c,s are the axial and meridian components of the tangent direction. -/
theorem cylinder_meridian {c s axial meridian : ℝ} (unit : c ^ 2 + s ^ 2 = 1) :
    s ^ 2 * (c * axial + s * meridian) +
      (2 * s * c - s * c) * (-s * axial + c * meridian) = s * meridian := by
  linear_combination (s * meridian) * unit

/-- North-to-south transport in a meridian of longitude φ reflects the
fixed laboratory angle α to 2φ+π−α. All those identifications together
make both pole functions constant. -/
theorem meridian_holonomy (north south : ℝ → ℝ)
    (parallel : ∀ φ α : ℝ, north α = south (2 * φ + Real.pi - α)) :
    ∀ α β : ℝ, north α = south β := by
  intro α β
  have h := parallel ((α + β - Real.pi) / 2) α
  convert h using 2
  ring

/-- Pointwise convergence of the cleared compatibility residual gives
an actual neighborhood of excluded shapes for a fixed nonzero limit. -/
theorem fixed_template_gap {ι : Type*} {l : Filter ι} {res : ι → ℝ} {limit : ℝ}
    (conv : Tendsto res l (𝓝 limit)) (nonzero : limit ≠ 0) : ∀ᶠ i in l, res i ≠ 0 :=
  conv.eventually_ne nonzero

/-- Angular sine moment. A normalized half-circle suffices for these
even powers, independently of which tangent direction is the reference. -/
def azimuthMoment (L : ℕ) : ℝ := (∫ x in 0..Real.pi, Real.sin x ^ (2 * L)) / Real.pi

theorem moment_pos (L : ℕ) : 0 < azimuthMoment L :=
  div_pos (integral_sin_pow_pos _) Real.pi_pos

/-- This exact recurrence avoids relying on a large-degree quadrature. -/
theorem moment_recurrence (L : ℕ) :
    (2 * (L : ℝ) + 2) * azimuthMoment (L + 1) =
      (2 * (L : ℝ) + 1) * azimuthMoment L := by
  simp only [azimuthMoment, Nat.mul_add, Nat.mul_one]
  rw [integral_sin_pow (2 * L)]
  simp [Nat.cast_mul, Real.sin_pi]
  field_simp

/-- The repaired lobe has positive averaged second pitch coefficient,
although its mean and its endpoint value agree on the full sphere. -/
theorem repaired_second_jet (L : ℕ) :
    let A : ℝ := L * (2 * (L : ℝ) + 3)
    (-(L : ℝ)) * (1 + A) * azimuthMoment L +
      ((L : ℝ) + 1) * A * azimuthMoment (L + 1) =
        (L : ℝ) * (2 * (L : ℝ) + 1) * azimuthMoment L / 2 := by
  dsimp
  linear_combination ((L : ℝ) * (2 * (L : ℝ) + 3) / 2) * moment_recurrence L

theorem repaired_jet_pos (L : ℕ) (active : 0 < L) :
    0 < (L : ℝ) * (2 * (L : ℝ) + 1) * azimuthMoment L / 2 := by
  have positive := moment_pos L
  positivity

/-- Integrate over an arbitrary positive mixture of repaired orders and
axes. The order may vary with the lobe. Positive total active weight
forces a positive mean second coefficient at the chosen normal. -/
theorem repaired_mixture {I : Type*} [MeasurableSpace I]
    (μ : MeasureTheory.Measure I) (w : I → ℝ) (L : I → ℕ) (active : ∀ x, 0 < L x)
    (nonneg : ∀ x, 0 ≤ w x) (mass : 0 < μ (Function.support w))
    (finite : MeasureTheory.Integrable (fun x =>
      w x * ((L x : ℝ) * (2 * (L x : ℝ) + 1) * azimuthMoment (L x) / 2)) μ) :
    0 < ∫ x, w x * ((L x : ℝ) * (2 * (L x : ℝ) + 1) * azimuthMoment (L x) / 2) ∂μ := by
  apply (MeasureTheory.integral_pos_iff_support_of_nonneg
    (fun x => mul_nonneg (nonneg x) (repaired_jet_pos _ (active x)).le) finite).mpr
  apply mass.trans_le
  apply MeasureTheory.measure_mono
  intro x hx
  exact mul_ne_zero hx (repaired_jet_pos _ (active x)).ne'

end PlasmaLean.Design.GrazingLaunchHolonomy
