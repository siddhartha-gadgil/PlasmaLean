/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.WallFluxPressure
public import PlasmaLean.Theory.Kinetic.ApproximateInvariant
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Relative energy for hot Maxwellian and regular cold populations

The comparison is a spatially uniform hot Maxwellian for each tagged hot species and a
harmonic magnetic guide H. The supplied collisionless evolution preserves total energy,
each hot count and entropy Casimir, and the harmonic magnetic cross term. Perfectly
specular, perfectly conducting boundary conditions motivate these conservation laws.
The results bound field energy in L² and changes of cold spatial probes. Conservation,
regular solution existence, and pointwise density or temperature bounds are separate inputs.
-/

public section
noncomputable section
namespace PlasmaLean.Kinetic.HotColdEnergy

open MeasureTheory Set
open scoped RealInnerProductSpace NNReal

variable {X : Type*} [MeasurableSpace X]

/-- Finite phase moments entering the Maxwellian comparison. -/
structure FiniteMoments (μ : Measure X) (K f : X → ℝ) : Prop where
  number : Integrable f μ
  entropy : Integrable (fun x => f x * Real.log (f x)) μ
  kinetic : Integrable (fun x => K x * f x) μ

/-- A tagged species at two times. The reference has log-density `logA - K / θ`, with
energy measured against the same phase-space reference measure at both times. -/
structure HotPair (X : Type*) [MeasurableSpace X] where
  μ : Measure X
  K : X → ℝ
  f : X → ℝ
  M : X → ℝ
  θ : ℝ
  logA : ℝ
  θ_pos : 0 < θ
  f_nonneg : ∀ᵐ x ∂μ, 0 ≤ f x
  M_pos : ∀ᵐ x ∂μ, 0 < M x
  maxwell : ∀ᵐ x ∂μ, θ * Real.log (M x) = θ * logA - K x
  current : FiniteMoments μ K f
  reference : FiniteMoments μ K M

namespace HotPair

/-- Kinetic energy of a phase density. -/
@[expose] def kinetic (s : HotPair X) (g : X → ℝ) : ℝ := ∫ x, s.K x * g x ∂s.μ

/-- Boltzmann's convex entropy Casimir, in a fixed density convention. -/
@[expose] def casimir (s : HotPair X) (g : X → ℝ) : ℝ := ∫ x, g x * Real.log (g x) ∂s.μ

/-- The Gibbs relative energy at the species' temperature, expanded in the three moments. -/
@[expose] def relative (s : HotPair X) : ℝ :=
  s.θ * (s.casimir s.f - s.casimir s.M) + (s.kinetic s.f - s.kinetic s.M) -
    s.θ * (1 + s.logA) * ((∫ x, s.f x ∂s.μ) - ∫ x, s.M x ∂s.μ)

/-- Conservation of the hot particle count and of its entropy Casimir. -/
structure Conserved (s : HotPair X) : Prop where
  count : (∫ x, s.f x ∂s.μ) = ∫ x, s.M x ∂s.μ
  entropy : s.casimir s.f = s.casimir s.M

private theorem tangent_entropy {f M : ℝ} (hf : 0 ≤ f) (hM : 0 < M) :
    0 ≤ f * Real.log f - M * Real.log M - (1 + Real.log M) * (f - M) := by
  rcases eq_or_lt_of_le hf with hz | hf
  · rw [← hz]
    linarith only [hM]
  · have h := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hM hf)) hf.le
    rw [Real.log_div hM.ne' hf.ne', sub_mul (M / f), div_mul_cancel₀ _ hf.ne', one_mul] at h
    linarith only [h]

/-- Positivity of hot relative energy, also when the actual phase density vanishes. -/
theorem relative_nonneg (s : HotPair X) : 0 ≤ s.relative := by
  let c := s.θ * (1 + s.logA)
  have hpos : ∀ᵐ x ∂s.μ, 0 ≤ s.θ * (s.f x * Real.log (s.f x) - s.M x * Real.log (s.M x)) +
      (s.K x * s.f x - s.K x * s.M x) - c * (s.f x - s.M x) := by
    filter_upwards [s.f_nonneg, s.M_pos, s.maxwell] with x hf hM hfit
    dsimp only [c]
    linarith only [mul_nonneg s.θ_pos.le (tangent_entropy hf hM),
      congrArg (fun y : ℝ => y * (s.f x - s.M x)) hfit]
  have h := integral_nonneg_of_ae hpos
  have hs := (s.current.entropy.sub s.reference.entropy).const_mul s.θ
  have hk : Integrable (fun x => s.K x * s.f x - s.K x * s.M x) s.μ :=
    s.current.kinetic.sub s.reference.kinetic
  have hn := (s.current.number.sub s.reference.number).const_mul c
  simp only [Pi.sub_apply] at hs hn
  have hsk : Integrable (fun x => s.θ * (s.f x * Real.log (s.f x) - s.M x * Real.log (s.M x)) +
      (s.K x * s.f x - s.K x * s.M x)) s.μ := hs.add hk
  rw [integral_sub hsk hn, integral_add hs hk, integral_const_mul,
    integral_sub s.current.entropy s.reference.entropy,
    integral_sub s.current.kinetic s.reference.kinetic, integral_const_mul,
    integral_sub s.current.number s.reference.number] at h
  exact h

/-- With hot number and Casimir conserved, the hot kinetic excess is the relative energy. -/
theorem relative_eq_excess (s : HotPair X) (h : s.Conserved) :
    s.relative = s.kinetic s.f - s.kinetic s.M := by simp [relative, h.count, h.entropy]

end HotPair

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Modulated energy identity. `F` can be the Hilbert space of square-integrable fields.
`a,b` are the electric and magnetic energy coefficients, and `budget` is the initial
cold kinetic energy when E initially vanishes and B initially equals H. -/
theorem modulated_identity (hot : ι → HotPair X) (conserved : ∀ i, (hot i).Conserved)
    (E B H : F) {a b cold budget : ℝ} (hcross : inner ℝ H (B - H) = 0)
    (energy : (∑ i, (hot i).kinetic (hot i).f) + cold + a * ‖E‖ ^ 2 + b * ‖B‖ ^ 2 =
      (∑ i, (hot i).kinetic (hot i).M) + budget + b * ‖H‖ ^ 2) :
    (∑ i, (hot i).relative) + cold + a * ‖E‖ ^ 2 + b * ‖B - H‖ ^ 2 = budget := by
  have hb := norm_add_sq_real H (B - H)
  rw [add_sub_cancel, hcross] at hb
  simp_rw [fun i => (hot i).relative_eq_excess (conserved i)]
  rw [Finset.sum_sub_distrib]
  linarith only [energy, congrArg (fun y : ℝ => b * y) hb]

/-- An upper energy and entropy inequality also suffices if the hot masses and the
magnetic harmonic pairing are preserved. The PDE construction supplying such a
weak solution is an independent analytic input. -/
theorem modulated_le (hot : ι → HotPair X) (E B H : F) {a b cold budget : ℝ}
    (count : ∀ i, (∫ x, (hot i).f x ∂(hot i).μ) = ∫ x, (hot i).M x ∂(hot i).μ)
    (entropy : ∀ i, (hot i).casimir (hot i).f ≤ (hot i).casimir (hot i).M)
    (hcross : inner ℝ H (B - H) = 0)
    (energy : (∑ i, (hot i).kinetic (hot i).f) + cold + a * ‖E‖ ^ 2 + b * ‖B‖ ^ 2 ≤
      (∑ i, (hot i).kinetic (hot i).M) + budget + b * ‖H‖ ^ 2) :
    (∑ i, (hot i).relative) + cold + a * ‖E‖ ^ 2 + b * ‖B - H‖ ^ 2 ≤ budget := by
  have hrel (i : ι) : (hot i).relative ≤ (hot i).kinetic (hot i).f - (hot i).kinetic (hot i).M := by
    simp only [HotPair.relative, count i, sub_self, mul_zero, sub_zero]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (hot i).θ_pos.le (sub_nonpos.mpr (entropy i))]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrel i)
  rw [Finset.sum_sub_distrib] at hsum
  have hb := norm_add_sq_real H (B - H)
  rw [add_sub_cancel, hcross] at hb
  linarith only [hsum, energy, congrArg (fun y : ℝ => b * y) hb]

omit [InnerProductSpace ℝ F] in
/-- Nonnegative cold kinetic energy and squared fields each draw from the same budget. -/
theorem cold_and_field_bounds (hot : ι → HotPair X) (E B H : F) {a b cold budget : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ cold)
    (balance : (∑ i, (hot i).relative) + cold + a * ‖E‖ ^ 2 + b * ‖B - H‖ ^ 2 ≤ budget) :
    cold ≤ budget ∧ a * ‖E‖ ^ 2 + b * ‖B - H‖ ^ 2 ≤ budget := by
  have hh := Finset.sum_nonneg (s := Finset.univ) fun i _ => (hot i).relative_nonneg
  constructor <;> linarith only [hh, hc, mul_nonneg ha (sq_nonneg ‖E‖),
    mul_nonneg hb (sq_nonneg ‖B - H‖), balance]

/-- Finite cold particle-number measure at one time. `transport` is ∇ψ·v and `speedSq`
is |v|². Writing these moments allows a spatially varying or measure-valued population. -/
structure ColdSlice (X : Type*) [MeasurableSpace X] where
  count : Measure X
  finite : IsFiniteMeasure count
  transport : X → ℝ
  speedSq : X → ℝ
  speed_nonneg : ∀ᵐ x ∂count, 0 ≤ speedSq x
  transport_int : Integrable transport count
  speed_int : Integrable speedSq count

namespace ColdSlice

/-- Cold nonrelativistic kinetic energy, in joules for SI inputs. -/
@[expose] def kinetic (s : ColdSlice X) (m : ℝ) : ℝ := m / 2 * ∫ x, s.speedSq x ∂s.count

/-- The cold kinetic energy is nonnegative for nonnegative particle mass. -/
theorem kinetic_nonneg (s : ColdSlice X) {m : ℝ} (hm : 0 ≤ m) : 0 ≤ s.kinetic m :=
  mul_nonneg (by positivity) (integral_nonneg_of_ae s.speed_nonneg)

/-- Lipschitz test-function current bounded using only count and cold kinetic energy. -/
theorem probe_rate (s : ColdSlice X) {m L N budget : ℝ} (hm : 0 < m) (hL : 0 ≤ L)
    (hN : 0 ≤ N) (hF : 0 ≤ budget) (hn : s.count.real univ ≤ N)
    (hk : s.kinetic m ≤ budget)
    (hgrad : ∀ᵐ x ∂s.count, s.transport x ^ 2 ≤ L ^ 2 * s.speedSq x) :
    |∫ x, s.transport x ∂s.count| ≤ L * Real.sqrt (2 * N * budget / m) := by
  let := s.finite
  have h1 : Integrable (fun _ : X => (1 : ℝ)) s.count := integrable_const _
  have h := WallFluxPressure.weighted_moment_sq_le s.count (w := fun _ => 1)
    (v := s.transport) (e := fun x => L ^ 2 * s.speedSq x) (by simp) hgrad h1
    (by simpa using s.transport_int) (by simpa using s.speed_int.const_mul (L ^ 2))
  simp only [one_mul, integral_const, smul_eq_mul, mul_one, integral_const_mul] at h
  have he : (∫ x, s.speedSq x ∂s.count) ≤ 2 * budget / m :=
    (le_div_iff₀ hm).2 (by unfold kinetic at hk; linarith only [hk])
  have hz := mul_le_mul hn (mul_le_mul_of_nonneg_left he (sq_nonneg L))
    (mul_nonneg (sq_nonneg L) (integral_nonneg_of_ae s.speed_nonneg)) hN
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  convert h.trans hz using 1
  ring

end ColdSlice

/-- Integrating a weak continuity balance bounds the displacement of the cold number
moment against a single spatial probe of gradient norm at most L. Specular reflection
supplies zero wall term. No pointwise density bound follows from this estimate. -/
theorem cold_probe_displacement (s : ℝ → ColdSlice X) (probe : ℝ → ℝ)
    {m L N budget T t : ℝ} (hm : 0 < m) (hL : 0 ≤ L) (hN : 0 ≤ N) (hF : 0 ≤ budget)
    (balance : ∀ u ∈ Icc 0 T, HasDerivAt probe (∫ x, (s u).transport x ∂(s u).count) u)
    (count : ∀ u ∈ Icc 0 T, (s u).count.real univ ≤ N)
    (kinetic : ∀ u ∈ Icc 0 T, (s u).kinetic m ≤ budget)
    (lip : ∀ u ∈ Icc 0 T, ∀ᵐ x ∂(s u).count, (s u).transport x ^ 2 ≤ L ^ 2 * (s u).speedSq x)
    (ht : t ∈ Icc 0 T) : |probe t - probe 0| ≤ t * L * Real.sqrt (2 * N * budget / m) := by
  have h := invariant_drift balance (fun u hu =>
    (s u).probe_rate hm hL hN hF (count u hu) (kinetic u hu) (lip u hu)) ht
  linarith only [h]

/-! ### Regular initial populations at the prescribed pressure -/

/-- The positive hot background has constant number density throughout the vessel. -/
@[expose] def hotNumber (n₀ β : ℝ) : ℝ := (1 - β) * n₀

/-- A smooth spatial cutoff χ between zero in the core and one at the edge sets the
cold number density. A strictly positive β removes the vanishing-variance interface. -/
@[expose] def coldNumber (n₀ β χ : ℝ) : ℝ := (β + 99 * χ) * n₀

/-- Density times temperature realizes exactly the two assigned partial pressures. The
sum of species densities is independent of β, and total pressure is independent of χ. -/
theorem initial_pressures {n₀ p₀ β δ χ : ℝ} (hn : 0 < n₀) (hp : 0 < p₀)
    (hβ : β ∈ Ioo 0 1) (hδ : δ ∈ Ioo 0 1) (hχ : 0 ≤ χ) :
    0 < hotNumber n₀ β ∧ 0 < coldNumber n₀ β χ ∧
    0 < (1 - δ) * p₀ / hotNumber n₀ β ∧ 0 < δ * p₀ / coldNumber n₀ β χ ∧
    hotNumber n₀ β * ((1 - δ) * p₀ / hotNumber n₀ β) = (1 - δ) * p₀ ∧
    coldNumber n₀ β χ * (δ * p₀ / coldNumber n₀ β χ) = δ * p₀ ∧
    (1 - δ) * p₀ + δ * p₀ = p₀ ∧ hotNumber n₀ β + coldNumber n₀ β χ = (1 + 99 * χ) * n₀ := by
  have hh := mul_pos (sub_pos.mpr hβ.2) hn
  have hc := mul_pos (show 0 < β + 99 * χ by linarith only [hβ.1, hχ]) hn
  unfold hotNumber coldNumber
  refine ⟨hh, hc, div_pos (mul_pos (sub_pos.mpr hδ.2) hp) hh,
    div_pos (mul_pos hδ.1 hp) hc, ?_, ?_, by ring, by ring⟩
  · rw [mul_comm ((1 - β) * n₀), div_mul_cancel₀ _ hh.ne']
  · rw [mul_comm ((β + 99 * χ) * n₀), div_mul_cancel₀ _ hc.ne']

/-- Mixture temperature is the pressure divided by total number density. At χ = 0
and χ = 1 it has the exact ratio 100:1 for any choice of the hot/cold split. -/
theorem temperature_contrast (p₀ n₀ β : ℝ) (hn : 0 < n₀) :
    p₀ / (hotNumber n₀ β + coldNumber n₀ β 0) =
      100 * (p₀ / (hotNumber n₀ β + coldNumber n₀ β 1)) := by
  have h0 : hotNumber n₀ β + coldNumber n₀ β 0 = n₀ := by unfold hotNumber coldNumber; ring
  have h1 : hotNumber n₀ β + coldNumber n₀ β 1 = 100 * n₀ := by
    unfold hotNumber coldNumber; ring
  rw [h0, h1]
  field_simp

/-- A regular, strictly positive one-dimensional Gaussian marginal with pressure p.
Three independent centered copies give the isotropic Maxwellian with scalar pressure p.
Number density n multiplies the probability law, and the particle mass is m. -/
theorem gaussian_pressure_realized {n m p : ℝ} (hn : 0 < n) (hm : 0 < m) (hp : 0 < p) :
    ∃ var : ℝ≥0, 0 < var ∧
      ProbabilityTheory.gaussianReal 0 var =
        volume.withDensity (ProbabilityTheory.gaussianPDF 0 var) ∧
      (∀ v, 0 < ProbabilityTheory.gaussianPDFReal 0 var v) ∧
      n * m * ProbabilityTheory.variance id (ProbabilityTheory.gaussianReal 0 var) = p := by
  let v : ℝ≥0 := ⟨p / (n * m), (div_pos hp (mul_pos hn hm)).le⟩
  have hv : 0 < v := div_pos hp (mul_pos hn hm)
  refine ⟨v, hv, ProbabilityTheory.gaussianReal_of_var_ne_zero _ hv.ne',
    fun u => ProbabilityTheory.gaussianPDFReal_pos _ _ _ hv.ne', ?_⟩
  rw [ProbabilityTheory.variance_id_gaussianReal]
  change n * m * (p / (n * m)) = p
  field_simp

/-- The three-dimensional product Gaussian has kinetic energy density exactly 3p/2
when its particle density, mass and one-coordinate variance give pressure p. -/
theorem gaussian_thermal_energy (var : ℝ≥0) {n m p : ℝ} (hp : n * m * var = p) :
    n * m / 2 * (∫ v : Fin 3 → ℝ, ∑ i, (v i) ^ 2
      ∂Measure.pi (fun _ : Fin 3 => ProbabilityTheory.gaussianReal 0 var)) = 3 / 2 * p := by
  let μ := fun _ : Fin 3 => ProbabilityTheory.gaussianReal 0 var
  have hv := ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := var)
  rw [ProbabilityTheory.variance_eq_integral measurable_id.aemeasurable] at hv
  simp only [id_eq, ProbabilityTheory.integral_id_gaussianReal, sub_zero] at hv
  have hi (i : Fin 3) : Integrable (fun v : Fin 3 → ℝ => (v i) ^ 2) (Measure.pi μ) := by
    apply integrable_comp_eval (X := fun _ : Fin 3 => ℝ) (μ := μ) (i := i) (f := fun x => x ^ 2)
    exact (ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := var) 2
      (by norm_num)).integrable_sq
  have he (i : Fin 3) : (∫ v : Fin 3 → ℝ, (v i) ^ 2 ∂Measure.pi μ) = var := by
    rw [integral_comp_eval (X := fun _ : Fin 3 => ℝ) (μ := μ) (i := i) (f := fun x => x ^ 2)
      (by fun_prop)]
    exact hv
  change n * m / 2 * (∫ v : Fin 3 → ℝ, ∑ i, (v i) ^ 2 ∂Measure.pi μ) = _
  rw [integral_finsetSum _ fun i _ => hi i]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [hp]

/-- A common spatial mixing rule preserves exact charge neutrality separately in each
tag whenever the reference D, T and electron counts are neutral. -/
theorem initial_neutrality {nD nT ne : ℝ} (neutral : nD + nT = ne) (β χ : ℝ) :
    hotNumber nD β + hotNumber nT β = hotNumber ne β ∧
    coldNumber nD β χ + coldNumber nT β χ = coldNumber ne β χ := by
  subst ne
  unfold hotNumber coldNumber
  constructor <;> ring

/-- The spatial Maxwellian variance stays smooth wherever its number density is positive.
Here Y may also include the velocity coordinates through the position projection. -/
theorem smooth_variance {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : Y → ℝ} (hn : ContDiff ℝ ⊤ n) (hpos : ∀ y, 0 < n y) {m p : ℝ} (hm : 0 < m) :
    ContDiff ℝ ⊤ (fun y => p / (n y * m)) := by
  exact contDiff_const.div (hn.mul contDiff_const) fun y => (mul_pos (hpos y) hm).ne'

/-- A smooth positive variance and smooth velocity coordinate give a smooth Gaussian
factor. Products of the three factors with a smooth density give the local Maxwellian. -/
theorem smooth_gaussian_factor {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {v z : Y → ℝ} (hv : ContDiff ℝ ⊤ v) (hz : ContDiff ℝ ⊤ z) (hpos : ∀ y, 0 < v y) :
    ContDiff ℝ ⊤ (fun y => (Real.sqrt (2 * Real.pi * v y))⁻¹ *
      Real.exp (-(z y) ^ 2 / (2 * v y))) := by
  have h1 (y : Y) : 2 * Real.pi * v y ≠ 0 := (mul_pos (by positivity) (hpos y)).ne'
  have h2 (y : Y) : Real.sqrt (2 * Real.pi * v y) ≠ 0 :=
    (Real.sqrt_pos.2 (mul_pos (by positivity) (hpos y))).ne'
  have h3 (y : Y) : 2 * v y ≠ 0 := (mul_pos (by norm_num) (hpos y)).ne'
  apply ContDiff.mul (((contDiff_const.mul hv).sqrt h1).inv h2)
  exact ((hz.pow 2).neg.div (contDiff_const.mul hv) h3).exp

/-- With zero initial E and B equal to H, the available relative-energy budget is
exactly δ times the whole initial nonrelativistic thermal stock, for every positive δ.
Volume is the volume of the entire vessel, even where the cold density is enhanced. -/
theorem initial_energy_split (δ p₀ V : ℝ) :
    3 / 2 * ((1 - δ) * p₀) * V + 3 / 2 * (δ * p₀) * V = 3 / 2 * p₀ * V ∧
    3 / 2 * (δ * p₀) * V = δ * (3 / 2 * p₀ * V) := by constructor <;> ring

end PlasmaLean.Kinetic.HotColdEnergy
