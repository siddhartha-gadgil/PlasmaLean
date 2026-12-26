/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Equilibrium.WallVirial
public import PlasmaLean.Theory.Fields.Subharmonic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import all PlasmaLean.Theory.Equilibrium.WallVirial

/-!
# Strength variation on a closed magnetic surface

Let a bounded three-dimensional region of volume `V` be filled with a vacuum
field tangent to its boundary. Set `S = |H|²`, and write `m,M` for bounds on
its boundary values. For any origin `o`, the signed support function is
`w = (x-o)·n` and `P = ∫max(w,0) dA`. The scalar Gauss test gives `∫w = 3V`.
The Maxwell affine test with tangent traction `S n/(2μ)` gives `∫wS = ∫S dV`.
The vacuum maximum principle bounds the latter by `VM`. Together these imply
`2VM ≤ (M-m)P`, including on a nonconvex wall where `w` changes sign.

The Euclidean theorem uses the existing affine-balance and maximum-principle
theorems. The surface Gauss identity and identification of the affine trace
with the normal traction are explicit geometric inputs. A surface can be
represented using any measured parametrization, with its area Jacobian.
-/

public section
noncomputable section

namespace PlasmaLean.Equilibrium.ClosedSurfaceStrength

open Set Filter MeasureTheory Vacuum WallVirial

variable {Y : Type*} [MeasurableSpace Y] {area : Measure Y}

/-- Integral of the positive part of the signed support function at an origin. -/
def positiveSupport (area : Measure Y) (w : Y → ℝ) : ℝ := ∫ y, max (w y) 0 ∂area

/-- Dot product of position relative to the chosen origin with the outer normal. -/
def normalSupport (r n : Y → Vec3) (y : Y) : ℝ :=
  n y 0 * r y 0 + n y 1 * r y 1 + n y 2 * r y 2

/-- Wall positions in the Cartesian frame of an arbitrary chosen origin. -/
def relativePosition (wall : Y → Euclid3) (o : Euclid3) (y : Y) (i : Fin 3) : ℝ :=
  wall y i - o i

/-- A tangent magnetic field exerts a normal vacuum traction satisfying
`2μt = S n`. Its affine wall work is the signed moment of the strength. -/
theorem normal_traction_trace {μ : ℝ} {r n t : Y → Vec3} {S : Y → ℝ}
    (hint : ∀ i, Integrable (fun y => t y i * r y i) area)
    (htraction : ∀ᵐ y ∂area, ∀ i, 2 * μ * t y i = S y * n y i) :
    2 * (μ * (wallMoment area r t 0 0 + wallMoment area r t 1 1 +
      wallMoment area r t 2 2)) = ∫ y, normalSupport r n y * S y ∂area := by
  simp only [wallMoment.eq_def]
  have h01 : Integrable (fun y => t y 0 * r y 0 + t y 1 * r y 1) area := (hint 0).add (hint 1)
  rw [← integral_add (hint 0) (hint 1), ← integral_add h01 (hint 2),
    ← mul_assoc, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [htraction] with y hy
  unfold normalSupport
  linear_combination r y 0 * hy 0 + r y 1 * hy 1 + r y 2 * hy 2

/-- A nonconvex boundary can have a negative signed support function. -/
theorem gauss_le_positiveSupport {w : Y → ℝ} {V : ℝ}
    (hw : Integrable w area) (hg : (∫ y, w y ∂area) = 3 * V) :
    3 * V ≤ positiveSupport area w := by
  rw [← hg]
  exact integral_mono hw hw.pos_part (fun y => le_max_left (w y) 0)

/-- An enclosing radius `R` bounds the signed support from above for unit
normals. Its product with wall area bounds the conditioning denominator,
without integrating the positive support exactly. -/
theorem positiveSupport_le_area_mul [IsFiniteMeasure area] {w : Y → ℝ} {R : ℝ}
    (hw : Integrable w area) (hR : 0 ≤ R) (hr : ∀ᵐ y ∂area, w y ≤ R) :
    positiveSupport area w ≤ area.real univ * R := by
  have h := integral_mono_ae hw.pos_part (integrable_const R)
    (hr.mono fun y hy => max_le hy hR)
  simpa only [positiveSupport, integral_const, smul_eq_mul] using h

/-- The factor 2 in the oscillation inequality comes from the difference
between the scalar Gauss test and the interior strength upper bound. -/
theorem oscillation_of_signed_virial {w S : Y → ℝ} {V M m : ℝ}
    (hw : Integrable w area) (hws : Integrable (fun y => w y * S y) area)
    (hlo : ∀ᵐ y ∂area, m ≤ S y) (hhi : ∀ᵐ y ∂area, S y ≤ M)
    (hg : (∫ y, w y ∂area) = 3 * V)
    (he : (∫ y, w y * S y ∂area) ≤ V * M) :
    2 * V * M ≤ (M - m) * positiveSupport area w := by
  have hp : (fun y => M * w y - w y * S y) ≤ᵐ[area]
      (fun y => (M - m) * max (w y) 0) := by
    filter_upwards [hlo, hhi] with y hylo hyhi
    by_cases hy : 0 ≤ w y
    · rw [max_eq_left hy]
      nlinarith [mul_nonneg hy (sub_nonneg.mpr hylo)]
    · rw [max_eq_right (le_of_not_ge hy), mul_zero]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hy) (sub_nonneg.mpr hyhi)]
  have hi := integral_mono_ae ((hw.const_mul M).sub hws)
    (hw.pos_part.const_mul (M - m)) hp
  change (∫ y, M * w y - w y * S y ∂area) ≤ ∫ y, (M - m) * max (w y) 0 ∂area at hi
  rw [integral_sub (hw.const_mul M) hws, integral_const_mul, integral_const_mul, hg] at hi
  unfold positiveSupport
  linarith

/-- Subtracting a translation normal component `l = t·n` preserves both
signed tests when total normal flux and total vacuum traction vanish.
The positive support integral is allowed to change. -/
theorem translated_moments {w l S : Y → ℝ} (hw : Integrable w area)
    (hl : Integrable l area) (hws : Integrable (fun y => w y * S y) area)
    (hls : Integrable (fun y => l y * S y) area)
    (hzero : (∫ y, l y ∂area) = 0) (hforce : (∫ y, l y * S y ∂area) = 0) :
    (∫ y, w y - l y ∂area) = (∫ y, w y ∂area) ∧
      (∫ y, (w y - l y) * S y ∂area) = ∫ y, w y * S y ∂area := by
  constructor
  · rw [integral_sub hw hl, hzero, sub_zero]
  · simp only [sub_mul, integral_sub hws hls, hforce, sub_zero]

private theorem strength_coordinates (H : Euclid3 → Euclid3) (x : Euclid3) :
    squareStrength (fun i => H x i) = normSqField H x := by
  simp [squareStrength, normSqField, Fin.sum_univ_three, add_assoc]

/-- Vacuum maximum principle plus the physical affine stress balance. The device
volume measure `ν` is finite and carried by the closure (normally restricted
Lebesgue volume). The surface data supply Gauss and the normal-traction trace
of the same affine balance. No sign restriction is placed on the support. -/
theorem vacuum_boundary_oscillation {Ω : Set Euclid3} {H : Euclid3 → Euclid3}
    {ν : Measure Euclid3} [IsFiniteMeasure ν] {μ V M m : ℝ}
    {W : Fin 3 → Fin 3 → ℝ} {wall : Y → Euclid3} {w : Y → ℝ}
    (hv : VacuumField Ω H) (hb : Bornology.IsBounded Ω)
    (hc : ContinuousOn H (closure Ω))
    (hsupp : ∀ᵐ x ∂ν, x ∈ closure Ω) (hV : ν.real univ = V)
    (ha : AffineBalance ν μ (fun _ => 0) (fun x i => H x i) W)
    (hwall : ∀ᵐ y ∂area, wall y ∈ frontier Ω)
    (hhi : ∀ x ∈ frontier Ω, normSqField H x ≤ M)
    (hlo : ∀ᵐ y ∂area, m ≤ normSqField H (wall y))
    (hw : Integrable w area) (hws : Integrable (fun y => w y * normSqField H (wall y)) area)
    (hg : (∫ y, w y ∂area) = 3 * V)
    (htrace : 2 * (μ * (W 0 0 + W 1 1 + W 2 2)) =
      ∫ y, w y * normSqField H (wall y) ∂area) :
    2 * V * M ≤ (M - m) * positiveSupport area w := by
  apply oscillation_of_signed_virial hw hws hlo (hwall.mono fun y hy => hhi (wall y) hy) hg
  have hint : Integrable (normSqField H) ν := by
    refine (((ha.field 0).integrable_sq.add (ha.field 1).integrable_sq).add
      (ha.field 2).integrable_sq).congr (ae_of_all _ fun x => ?_)
    exact strength_coordinates H x
  have hm := integral_mono_ae hint (integrable_const M)
    (hsupp.mono fun x hx => hv.normSq_le_of_frontier hb hc hhi x hx)
  simp only [integral_const, smul_eq_mul, hV] at hm
  have h := ha.full
  simp only [integral_zero, mul_zero, zero_add, strength_coordinates] at h
  linarith

/-- Restricted Euclidean volume and the physical surface normal traction.
The geometric input is the scalar divergence theorem for the chosen origin;
the nine weak momentum tests are exactly the repository's `AffineBalance`. -/
theorem vacuum_boundary_oscillation_of_normal_traction {Ω : Set Euclid3}
    {H : Euclid3 → Euclid3} {μ M m : ℝ} {wall : Y → Euclid3} {o : Euclid3}
    {n t : Y → Vec3}
    (hv : VacuumField Ω H) (hb : Bornology.IsBounded Ω) (hc : ContinuousOn H (closure Ω))
    (hwall : ∀ᵐ y ∂area, wall y ∈ frontier Ω)
    (hhi : ∀ x ∈ frontier Ω, normSqField H x ≤ M)
    (hlo : ∀ᵐ y ∂area, m ≤ normSqField H (wall y))
    (ha : AffineBalance (volume.restrict Ω) μ (fun _ => 0) (fun x i => H x i)
      (wallMoment area (relativePosition wall o) t))
    (hw : Integrable (normalSupport (relativePosition wall o) n) area)
    (hws : Integrable (fun y => normalSupport (relativePosition wall o) n y *
      normSqField H (wall y)) area)
    (hg : (∫ y, normalSupport (relativePosition wall o) n y ∂area) = 3 * volume.real Ω)
    (hint : ∀ i, Integrable (fun y => t y i * relativePosition wall o y i) area)
    (htraction : ∀ᵐ y ∂area, ∀ i, 2 * μ * t y i = normSqField H (wall y) * n y i) :
    2 * volume.real Ω * M ≤ (M - m) * positiveSupport area
      (normalSupport (relativePosition wall o) n) := by
  let : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr (hb.measure_lt_top (μ := volume)).ne
  exact vacuum_boundary_oscillation hv hb hc
    ((ae_restrict_mem hv.isOpen.measurableSet).mono fun x hx => subset_closure hx)
    (by simp [Measure.real]) ha hwall hhi hlo hw hws hg (normal_traction_trace hint htraction)

/-- A genuinely nonzero filled guide cannot have constant strength on its
whole frontier. Here the surface input consists of the two signed scalar
divergence tests. The physical normal traction produces the magnetic one. -/
theorem nonconstant_frontier_strength {Ω : Set Euclid3} {H : Euclid3 → Euclid3}
    {wall : Y → Euclid3} {w : Y → ℝ} {x : Euclid3}
    (hv : VacuumField Ω H) (hb : Bornology.IsBounded Ω) (hc : ContinuousOn H (closure Ω))
    (hx : x ∈ Ω) (hHx : H x ≠ 0) (hV : 0 < volume.real Ω)
    (hwall : ∀ᵐ y ∂area, wall y ∈ frontier Ω)
    (hg : (∫ y, w y ∂area) = 3 * volume.real Ω)
    (he : (∫ x in Ω, normSqField H x) = ∫ y, w y * normSqField H (wall y) ∂area)
    (henergy : IntegrableOn (normSqField H) Ω) :
    ¬ ∃ c, ∀ y ∈ frontier Ω, normSqField H y = c := by
  rintro ⟨c, heq⟩
  let : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr (hb.measure_lt_top (μ := volume)).ne
  have hmax := hv.normSq_le_of_frontier hb hc (fun y hy => (heq y hy).le)
  have hpos : 0 < c := lt_of_lt_of_le (by
    rw [normSqField_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hHx)) (hmax x (subset_closure hx))
  have hbound := integral_mono_ae henergy (integrable_const c)
    ((ae_restrict_mem hv.isOpen.measurableSet).mono fun y hy => hmax y (subset_closure hy))
  have hs : (fun y => w y * normSqField H (wall y)) =ᵐ[area] (fun y => w y * c) :=
    hwall.mono fun y hy => congrArg (fun s => w y * s) (heq (wall y) hy)
  have htest : (∫ y, w y * normSqField H (wall y) ∂area) = 3 * volume.real Ω * c := by
    rw [integral_congr_ae hs, integral_mul_const, hg]
  rw [← he] at htest
  simp only [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ] at hbound
  change _ ≤ volume.real Ω * c at hbound
  linarith [mul_pos hV hpos]

/-- A positive boundary maximum and positive filled volume force a strict gap
between strength bounds. For a nonzero field, the maximum principle ensures
a positive boundary upper bound by evaluation at a nonzero interior point. -/
theorem strict_strength_gap {V M m P : ℝ} (hV : 0 < V) (hM : 0 < M)
    (hP : 0 ≤ P) (h : 2 * V * M ≤ (M - m) * P) : m < M := by
  by_contra! hn
  have hl := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) hP
  linarith [mul_pos hV hM]

/-- Bounding the pressure-jump residual `d+cS` at both strength extrema
costs at least `|d|(M-m)/(M+m)` in uniform error. Here `c` is arbitrary. -/
theorem proportional_trace_minimax {m M d c δ : ℝ} (hm : 0 ≤ m) (hMm : m ≤ M)
    (hem : |d + c * m| ≤ δ) (heM : |d + c * M| ≤ δ) :
    (M - m) * |d| ≤ (M + m) * δ := by
  calc
    (M - m) * |d| = |M * (d + c * m) - m * (d + c * M)| := by
      rw [show M * (d + c * m) - m * (d + c * M) = (M - m) * d by ring,
        abs_mul, abs_of_nonneg (sub_nonneg.mpr hMm)]
    _ ≤ |M * (d + c * m)| + |m * (d + c * M)| := abs_sub _ _
    _ = M * |d + c * m| + m * |d + c * M| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hm.trans hMm), abs_of_nonneg hm]
    _ ≤ M * δ + m * δ := add_le_add (mul_le_mul_of_nonneg_left hem (hm.trans hMm))
        (mul_le_mul_of_nonneg_left heM hm)
    _ = (M + m) * δ := by ring

/-- Geometry-only lower bound on total-pressure mismatch for traces that are
constant multiples of the same guide. For permeability μ and factors k₊,k₋,
`c=(k₊²-k₋²)/(2μ)` and `d=p₊-p₋`. The two endpoint hypotheses follow from
a uniform residual bound when `m,M` are the attained wall strength extrema. -/
theorem pressure_matching_error {V m M P d c δ : ℝ}
    (hV : 0 < V) (hM : 0 < M) (hm : 0 ≤ m) (hMm : m ≤ M)
    (hP : 3 * V ≤ P) (ho : 2 * V * M ≤ (M - m) * P)
    (hem : |d + c * m| ≤ δ) (heM : |d + c * M| ≤ δ) :
    |d| * V / (P - V) ≤ δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hem
  have he := proportional_trace_minimax hm hMm hem heM
  have h1 : (M - m) * (|d| + δ) ≤ 2 * M * δ := by nlinarith only [he]
  have h2 : (2 * M) * (V * (|d| + δ)) ≤ (2 * M) * (δ * P) := calc
    _ = (2 * V * M) * (|d| + δ) := by ring
    _ ≤ ((M - m) * P) * (|d| + δ) := mul_le_mul_of_nonneg_right ho (add_nonneg (abs_nonneg _) hδ)
    _ = ((M - m) * (|d| + δ)) * P := by ring
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ P)
  have h3 : V * (|d| + δ) ≤ δ * P := by
    exact (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * M)).mp h2
  apply (div_le_iff₀ (by linarith : 0 < P - V)).mpr
  nlinarith only [h3]

/-- Positive pressure jump in absolute value forces positive mismatch for every
choice of the two proportional-trace amplitudes. -/
theorem positive_pressure_matching_error {V m M P d c δ : ℝ}
    (hV : 0 < V) (hM : 0 < M) (hm : 0 ≤ m) (hMm : m ≤ M)
    (hP : 3 * V ≤ P) (ho : 2 * V * M ≤ (M - m) * P) (hd : d ≠ 0)
    (hem : |d + c * m| ≤ δ) (heM : |d + c * M| ≤ δ) : 0 < δ :=
  lt_of_lt_of_le (div_pos (mul_pos (abs_pos.mpr hd) hV) (by linarith))
    (pressure_matching_error hV hM hm hMm hP ho hem heM)

/-- A certified upper bound `U` for the conditioning integral also gives a
pressure-error floor. For instance, one may take enclosing radius times area. -/
theorem pressure_matching_error_of_support_ceiling {V m M P U d c δ : ℝ}
    (hV : 0 < V) (hM : 0 < M) (hm : 0 ≤ m) (hMm : m ≤ M)
    (hP : 3 * V ≤ P) (hU : P ≤ U) (ho : 2 * V * M ≤ (M - m) * P)
    (hem : |d + c * m| ≤ δ) (heM : |d + c * M| ≤ δ) :
    |d| * V / (U - V) ≤ δ :=
  pressure_matching_error hV hM hm hMm (hP.trans hU)
    (ho.trans (mul_le_mul_of_nonneg_left hU (sub_nonneg.mpr hMm))) hem heM

end PlasmaLean.Equilibrium.ClosedSurfaceStrength
