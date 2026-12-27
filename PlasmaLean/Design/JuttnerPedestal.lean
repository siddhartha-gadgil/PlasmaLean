module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

/-!
# A diffuse planar pressure edge with relativistic thermal tails

SI units, except that rest and kinetic energies in the rigidity bound are in keV.
The Vlasov--Maxwell construction uses two ignorable planar coordinates. The
arithmetic here uses the normal pressure first integral and independent species
marginals of that construction.
-/
public section
noncomputable section
namespace PlasmaLean.Design.JuttnerPedestal
open Real MeasureTheory Filter Set
open scoped Topology

/-- Each tangential canonical-momentum cutoff is constant on a normal
momentum fibre. The normal kinetic pressure on that fibre equals temperature
times density, for the relativistic Boltzmann derivative as well. -/
theorem normal_moment {f v : ℝ → ℝ} {θ : ℝ} (temp : 0 < θ)
    (boltzmann : ∀ p, HasDerivAt f (-(v p * f p) / θ) p)
    (density : Integrable f) (pressure : Integrable (fun p => p * v p * f p))
    (left : Tendsto (fun p => p * f p) atBot (𝓝 0))
    (right : Tendsto (fun p => p * f p) atTop (𝓝 0)) :
    (∫ p, p * v p * f p) = θ * ∫ p, f p := by
  have der (p : ℝ) : HasDerivAt (fun q => q * f q)
      (f p - θ⁻¹ * (p * v p * f p)) p := by
    have h := (hasDerivAt_id p).mul (boltzmann p)
    change HasDerivAt (fun q => q * f q) (1 * f p + p * (-(v p * f p) / θ)) p at h
    convert h using 1
    rw [div_eq_mul_inv]
    ring
  have h := integral_of_hasDerivAt_of_tendsto der
    (density.sub (pressure.const_mul θ⁻¹)) left right
  rw [integral_sub density (pressure.const_mul θ⁻¹), integral_const_mul, sub_self] at h
  field_simp [temp.ne'] at h
  linarith

/-- The positive first integral solves planar Ampère's equation with the
current obtained by differentiating normal pressure in the potential. -/
theorem ampere_from_energy {a w P : ℝ → ℝ} {x u μ p j w' : ℝ}
    (potential : HasDerivAt a (w x) x) (magnetic : HasDerivAt w w' x)
    (pressure : HasDerivAt P j (a x)) (forward : 0 < w x)
    (energy : ∀ y, w y ^ 2 = u ^ 2 + 2 * μ * (p - P (a y))) : w' = -μ * j := by
  have left : HasDerivAt (fun y => w y ^ 2) (2 * w x * w') x := by
    convert magnetic.mul magnetic using 1
    · ext y
      simp [pow_two]
    · ring
  have right : HasDerivAt (fun y => u ^ 2 + 2 * μ * (p - P (a y)))
      (2 * μ * (-(j * w x))) x := by
    convert (((pressure.comp x potential).const_sub p).const_mul (2 * μ)).const_add (u ^ 2)
      using 1
    simp
  rw [show (fun y => w y ^ 2) = _ from funext energy] at left
  have balance := left.unique right
  have prod : w x * (w' + μ * j) = 0 := by linarith only [balance]
  have h := (mul_eq_zero.mp prod).resolve_left forward.ne'
  exact sub_eq_zero.mp (by simpa [sub_neg_eq_add] using h)

/-- The positive-axis branch of the wide fixed-guide limiting sheet has
a strictly positive projection on its magnetic jump. -/
theorem nominal_projection {z d u η b : ℝ} (hz : 0 ≤ z) (hd : 0 < d)
    (fieldLo : 26.207 ≤ b) (fieldHi : b ≤ 26.209)
    (pitch : η ≤ 0.49 / 32) (axial : z ^ 2 * (1 + η) = b)
    (jump : d ^ 2 = b + 25 - 10 * z) (proj : u * d = 5 * (z - 5)) :
    5.08 < z ∧ d < 0.64 ∧ 0.625 < u := by
  have hz' : 5.08 < z := by
    by_contra! h
    nlinarith only [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr pitch),
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ z + 5.08 by linarith), axial, fieldLo]
  have hd' : d < 0.64 := by nlinarith [sq_nonneg (d - 0.64)]
  refine ⟨hz', hd', ?_⟩
  by_contra! h
  nlinarith only [proj, hz', hd', mul_nonneg (sub_nonneg.mpr h) hd.le]

/-- With the potential set to zero at half pressure, monotonicity of the
normal pressure supplies this slope margin everywhere on the cold side. -/
theorem outer_slope {u v μp fraction : ℝ} (hu : 0.62 ≤ u) (hv : 0 ≤ v)
    (pressure : 0.603 ≤ μp) (cold : fraction ≤ 1 / 2)
    (energy : v ^ 2 = u ^ 2 + 2 * μp * (1 - fraction)) : 0.99 < v := by
  by_contra! h
  nlinarith only [energy, pressure, mul_nonneg (by linarith : 0 ≤ μp)
      (show 0 ≤ 1 / 2 - fraction by linarith), mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 0.99 + v by linarith), mul_nonneg (show 0 ≤ u - 0.62 by linarith)
      (show 0 ≤ u + 0.62 by linarith)]

/-- At half-pressure plus 0.41 m all moderately energetic triples have
zero cutoff weight, in tesla-metres of tangential canonical momentum per charge. -/
theorem cutoff_clearance {a yD yT ye : ℝ} (ha : 0.41 * 0.99 ≤ a)
    (hD : -0.18 ≤ yD) (hT : -0.22 ≤ yT) (he : -0.004 ≤ ye) :
    0.001 < a + yD + yT + ye := by linarith

/-- Relativistic rigidity of a particle at or below 750 keV.
The permitted bound uses an upper rest energy and a lower light speed. -/
theorem rigidity {K M U c R limit : ℝ} (hK : 0 ≤ K) (cap : K ≤ 750)
    (hM : 0 ≤ M) (mass : M ≤ U) (hc : 2.99e8 ≤ c)
    (hl : 0 ≤ limit) (shell : (c * R) ^ 2 = 1e6 * K * (K + 2 * M))
    (room : 1e6 * 750 * (750 + 2 * U) < (2.99e8 * limit) ^ 2) :
    R < limit := by
  by_contra! h
  have h₁ : 1e6 * K * (K + 2 * M) ≤ 1e6 * 750 * (750 + 2 * U) := by gcongr
  have h₂ : 2.99e8 * limit ≤ c * R := by gcongr
  have h₃ := pow_le_pow_left₀ (show 0 ≤ 2.99e8 * limit by positivity) h₂ 2
  linarith only [h₁, h₃, shell, room]

/-- Squared SI clearances cover deuterons, tritons and electrons,
in that order, including their full rest-energy intervals. -/
theorem species_rigidity_margins :
    (1e6 * 750 * (750 + 2 * 1877000) : ℝ) < (2.99e8 * 0.18) ^ 2 ∧
    (1e6 * 750 * (750 + 2 * 2810000) : ℝ) < (2.99e8 * 0.22) ^ 2 ∧
    (1e6 * 750 * (750 + 2 * 512) : ℝ) < (2.99e8 * 0.004) ^ 2 := by norm_num

/-- Uniform polynomial envelope for the normalized Jüttner energy density
at energies above one temperature, after removing the Boltzmann factor. -/
theorem juttner_envelope {x τ Z : ℝ} (hx : 1 ≤ x) (ht : 0 ≤ τ) (cap : τ ≤ 0.03)
    (norm : 2 / 9 ≤ Z) :
    Real.sqrt x * (1 + τ * x) * Real.sqrt (1 + τ * x / 2) / Z ≤ 5 * x ^ 3 := by
  have px : 0 ≤ x := by linarith
  have ptx : 0 ≤ τ * x := mul_nonneg ht px
  have h₁ : Real.sqrt x ≤ x := (Real.sqrt_le_iff.mpr ⟨px, by nlinarith [sq_nonneg (x-1)]⟩)
  have h₂ : 1 + τ * x ≤ 1.03 * x := by nlinarith [mul_nonneg (sub_nonneg.mpr cap) px]
  have h₃ : Real.sqrt (1 + τ * x / 2) ≤ 1 + τ * x / 4 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith [sq_nonneg (τ*x)]
  have h₄ : 1 + τ * x / 4 ≤ 1.0075 * x := by nlinarith [mul_nonneg (sub_nonneg.mpr cap) px]
  have h₅ : Real.sqrt x * (1 + τ*x) * Real.sqrt (1 + τ*x/2) ≤
      x * (1.03*x) * (1.0075*x) := by
    gcongr
    linarith
  apply (div_le_iff₀ (show 0 < Z by linarith)).mpr
  nlinarith only [h₅, mul_nonneg (sub_nonneg.mpr norm) (pow_nonneg px 3), pow_nonneg px 3]

/-- Evaluation of the quartic upper tail used both for the total hot mean
and the rare-event bound at fifty temperatures. -/
theorem fourth_tail (t : ℝ) :
    (∫ x in Ioi t, x^4 * exp (-x)) =
    (t^4 + 4*t^3 + 12*t^2 + 24*t + 24) * exp (-t) := by
  let F := fun x : ℝ => -(x^4 + 4*x^3 + 12*x^2 + 24*x + 24) * exp (-x)
  have dF : ∀ x ∈ Ici t, HasDerivAt F (x^4 * exp (-x)) x := by
    intro x _
    have d := hasDerivAt_id x
    have dP := (((((d.pow 4).add ((d.pow 3).const_mul 4)).add
      ((d.pow 2).const_mul 12)).add (d.const_mul 24)).add_const 24).neg
    convert dP.mul d.neg.exp using 1
    · ext y
      rfl
    · simp [id]
      ring
  have ht (i : ℕ) := tendsto_pow_mul_exp_neg_atTop_nhds_zero i
  have tend := (((((ht 4).add ((ht 3).const_mul 4)).add
    ((ht 2).const_mul 12)).add ((ht 1).const_mul 24)).add ((ht 0).const_mul 24)).neg
  have hF : Tendsto F atTop (𝓝 0) := by
    convert tend using 1
    · ext x
      simp [F]
      ring
    · norm_num
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' dF (fun x _ => by positivity) hF]
  simp [F]
  ring

/-- The exponential tail is bounded with exact rational exponential data. -/
theorem exp_tail : exp (-50 : ℝ) < 3e-22 := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7)
    (show 2.7 ≤ exp 1 by linarith [exp_one_gt_d9]) 50
  have he : exp (50 : ℝ) = (exp 1)^50 := by
    rw [show (50 : ℝ) = (50 : ℕ) * (1 : ℝ) by norm_num, exp_natCast_mul]
  rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num), he]
  linarith only [h]

/-- Integrating a union bound for the three independent hot momenta.
The tagged particle's energy and its own rare event may be correlated. -/
theorem tagged_tail {cost other₁ other₂ own : ℝ}
    (self : own ≤ 5 * ∫ x in Ioi (50 : ℝ), x ^ 4 * exp (-x))
    (otherFirst : other₁ ≤ (5 / 50 : ℝ) * ∫ x in Ioi (50 : ℝ), x ^ 4 * exp (-x))
    (otherSecond : other₂ ≤ (5 / 50 : ℝ) * ∫ x in Ioi (50 : ℝ), x ^ 4 * exp (-x))
    (total : cost ≤ own + 121 * (other₁ + other₂)) : cost < 1e-13 := by
  rw [fourth_tail] at self otherFirst otherSecond
  linarith only [self, otherFirst, otherSecond, total, exp_tail]

/-- The union of the three high-energy draws bounds the cold density
fraction and, by reflection, the pressure deficit on the hot side. -/
theorem density_tail {cold hot : ℝ}
    (unionBound : cold ≤ (3 / 10 : ℝ) * ∫ x in Ioi (50 : ℝ), x ^ 4 * exp (-x))
    (reflect : 1 - hot ≤ cold) : cold < 1e-15 ∧ 1 - 1e-15 < hot := by
  rw [fourth_tail] at unionBound
  constructor <;> linarith only [unionBound, reflect, exp_tail]

/-- Total gross kinetic energy incident per unit area and time in a
specular stationary slab with the three prescribed hot densities. -/
theorem wall_incidence {d t e flux : ℝ} (hd : d ≤ 1e-13) (ht : t ≤ 1e-13)
    (he : e ≤ 1e-13)
    (wall : flux ≤ 3e8 * (15 * 1.602176634e-16) * (5e19 * d + 5e19 * t + 1e20 * e)) :
    flux < 15 := by linarith

end PlasmaLean.Design.JuttnerPedestal
