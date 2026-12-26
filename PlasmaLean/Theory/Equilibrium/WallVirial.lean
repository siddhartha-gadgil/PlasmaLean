/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Kernel.Equilibrium
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases

/-!
# Affine stress tests for a plasma bounded by a wall

Laboratory Cartesian components 0, 1, 2 correspond to X, Y, Z. For constant positive
permeability μ, the physical static scalar-pressure magnetic stress is
σ = (p + |B|²/(2μ))I − B⊗B/μ. The entries used below are those of μσ. A wall moment,
in contrast, uses the physical traction t = σn and equals ∫ tᵢ xⱼ dS.

On the full Euclidean device, distributional force balance and the normal stress trace
give ∫ Ω σᵢⱼ = ∫ ∂Ω tᵢ xⱼ by testing against xⱼeᵢ. Internal sheets with balanced traction
cancel in this integration. AffineBalance records these weak tests as physical inputs;
it does not derive them from a wall shape. The measure can be volume restricted to Ω.
A source, material membrane force, anisotropic particle pressure, electric stress or
time derivative of momentum requires its corresponding term in the balance.

The horizontal dilation (X,Y,0) retains only B_Z² in the magnetic contraction. Comparing
to a filled harmonic vacuum H therefore gives an integrated pressure ceiling even when
the interior field changes. The full dilation (X,Y,Z) gives a stronger equality if the
cut flux also matches. For divergence-free tangent fields on a solid torus, cut along a
meridional disk and integrate (B−H)·∇Φ, where H = ∇Φ on the cut torus. The wall term
vanishes and the two cut faces give the jump of Φ times the cut-flux difference, hence
zero for matching flux. The rigidity theorem takes this orthogonality as its explicit
geometric input. Fixing a line circulation of a field with current need not fix its cut flux.
-/

public section
namespace PlasmaLean.Equilibrium.WallVirial

open MeasureTheory

/-- Squared Euclidean field strength in the laboratory frame. -/
@[expose] def squareStrength (b : Vec3) : ℝ := b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2

/-- Component of μσ with μ in SI units. -/
@[expose] noncomputable def stress (μ p : ℝ) (B : Vec3) (i j : Fin 3) : ℝ :=
  (if i = j then μ*p + squareStrength B/2 else 0) - B i * B j

/-- Test against the physical displacement xⱼ eᵢ at the wall. -/
noncomputable def wallMoment {Y : Type*} [MeasurableSpace Y] (area : Measure Y)
    (position traction : Y → Vec3) (i j : Fin 3) : ℝ :=
  ∫ y, traction y i * position y j ∂area

/-- Matching the actual traction suffices to match all affine wall moments. -/
theorem wallMoment_eq_of_traction {Y : Type*} [MeasurableSpace Y] {area : Measure Y}
    (position : Y → Vec3) {t₁ t₂ : Y → Vec3} (h : t₁ =ᵐ[area] t₂) :
    wallMoment area position t₁ = wallMoment area position t₂ := by
  funext i j
  exact integral_congr_ae (h.mono fun y hy => congrArg (fun v : Vec3 => v i * position y j) hy)

/-- Two horizontal normal stresses omit both horizontal magnetic components. -/
theorem horizontal_contraction (μ p : ℝ) (B : Vec3) :
    stress μ p B 0 0 + stress μ p B 1 1 = 2*μ*p + B 2 ^ 2 := by
  simp [stress, squareStrength]
  ring

/-- The full trace retains half the magnetic strength squared in μ-normalization. -/
theorem full_contraction (μ p : ℝ) (B : Vec3) :
    stress μ p B 0 0 + stress μ p B 1 1 + stress μ p B 2 2 =
      3*μ*p + squareStrength B/2 := by
  rw [horizontal_contraction]
  simp [stress, squareStrength]
  ring

variable {X : Type*} [MeasurableSpace X]

/-- Volume-integrable pressure, finite magnetic energy, and all affine stress moments;
W measures physical wall work before multiplying by μ. -/
structure AffineBalance (ν : Measure X) (μ : ℝ) (p : X → ℝ) (B : X → Vec3)
    (W : Fin 3 → Fin 3 → ℝ) : Prop where
  /-- Integrability of the pressure over the device. -/
  pressure : Integrable p ν
  /-- Square-integrability of each laboratory magnetic component. -/
  field : ∀ i, MemLp (fun x => B x i) 2 ν
  /-- Weak force balance for each displacement xⱼeᵢ with its boundary moment. -/
  test : ∀ i j, (∫ x, stress μ (p x) (B x) i j ∂ν) = μ * W i j

variable {ν : Measure X} {μ : ℝ} {p q : X → ℝ} {B H : X → Vec3}
  {W V : Fin 3 → Fin 3 → ℝ}

private theorem strength_integrable {F : X → Vec3} (h : ∀ i, MemLp (fun x => F x i) 2 ν) :
    Integrable (fun x => squareStrength (F x)) ν :=
  ((h 0).integrable_sq.add (h 1).integrable_sq).add (h 2).integrable_sq

private theorem diagonal_integrable (h : AffineBalance ν μ p B W) (i : Fin 3) :
    Integrable (fun x => stress μ (p x) (B x) i i) ν := by
  convert ((h.pressure.const_mul μ).add ((strength_integrable h.field).div_const 2)).sub
    (h.field i).integrable_sq using 1
  funext x
  simp [stress, sq]

/-- Horizontal dilation, including the physical boundary moment for this state. -/
theorem AffineBalance.horizontal (h : AffineBalance ν μ p B W) :
    2*μ*(∫ x, p x ∂ν) + (∫ x, B x 2 ^ 2 ∂ν) = μ*(W 0 0 + W 1 1) := by
  calc
    _ = ∫ x, 2*μ*p x + B x 2 ^ 2 ∂ν := by
      rw [integral_add (h.pressure.const_mul (2*μ)) (h.field 2).integrable_sq,
        integral_const_mul]
    _ = ∫ x, stress μ (p x) (B x) 0 0 + stress μ (p x) (B x) 1 1 ∂ν := by
      simp only [horizontal_contraction]
    _ = _ := by
      rw [integral_add (diagonal_integrable h 0) (diagonal_integrable h 1), h.test, h.test]
      ring

/-- Full dilation, including its physical boundary work. -/
theorem AffineBalance.full (h : AffineBalance ν μ p B W) :
    3*μ*(∫ x, p x ∂ν) + (∫ x, squareStrength (B x) ∂ν)/2 =
      μ*(W 0 0 + W 1 1 + W 2 2) := by
  calc
    _ = ∫ x, 3*μ*p x + squareStrength (B x)/2 ∂ν := by
      rw [integral_add (h.pressure.const_mul (3*μ)) ((strength_integrable h.field).div_const 2),
        integral_const_mul, integral_div]
    _ = ∫ x, stress μ (p x) (B x) 0 0 + stress μ (p x) (B x) 1 1 +
        stress μ (p x) (B x) 2 2 ∂ν := by simp only [full_contraction]
    _ = _ := by
      have hi : Integrable (fun x => stress μ (p x) (B x) 0 0 + stress μ (p x) (B x) 1 1) ν :=
        (diagonal_integrable h 0).add (diagonal_integrable h 1)
      rw [integral_add hi
          (diagonal_integrable h 2),
        integral_add (diagonal_integrable h 0) (diagonal_integrable h 1), h.test, h.test, h.test]
      ring

/-- The exact pressure-excess identity can be used with unequal tractions. -/
theorem horizontal_comparison (hB : AffineBalance ν μ p B W) (hH : AffineBalance ν μ q H V) :
    2*μ*(∫ x, p x - q x ∂ν) + (∫ x, B x 2 ^ 2 ∂ν) - (∫ x, H x 2 ^ 2 ∂ν) =
      μ*((W 0 0 + W 1 1) - (V 0 0 + V 1 1)) := by
  rw [integral_sub hB.pressure hH.pressure]
  linarith only [hB.horizontal, hH.horizontal]

/-- Every interior field obeys this ceiling when the horizontal traction mismatch is capped. -/
theorem pressure_ceiling (hB : AffineBalance ν μ p B W) (hH : AffineBalance ν μ q H V)
    (hμ : 0 ≤ μ) {allowance : ℝ} (hwork : (W 0 0 + W 1 1) - (V 0 0 + V 1 1) ≤ allowance) :
    2*μ*(∫ x, p x - q x ∂ν) ≤ (∫ x, H x 2 ^ 2 ∂ν) + μ*allowance := by
  linarith only [horizontal_comparison hB hH, mul_le_mul_of_nonneg_left hwork hμ,
    integral_nonneg (μ := ν) (fun x => sq_nonneg (B x 2))]

/-- A uniform bound on the squared vertical guide component gives a finite-volume
pressure ceiling, with a separate allowance for extra affine work at the wall. -/
theorem pressure_ceiling_of_vertical_bound [IsFiniteMeasure ν]
    (hB : AffineBalance ν μ p B W) (hH : AffineBalance ν μ q H V)
    (hμ : 0 ≤ μ) {allowance vertical : ℝ}
    (hw : (W 0 0 + W 1 1) - (V 0 0 + V 1 1) ≤ allowance)
    (hv : ∀ᵐ x ∂ν, H x 2 ^ 2 ≤ vertical ^ 2) :
    2*μ*(∫ x, p x - q x ∂ν) ≤ ν.real Set.univ * vertical ^ 2 + μ*allowance := by
  have hi := integral_mono_ae (hH.field 2).integrable_sq (integrable_const (vertical^2)) hv
  rw [integral_const, smul_eq_mul] at hi
  linarith only [hi, pressure_ceiling hB hH hμ hw]

/-- Off-diagonal affine tests give the magnetic shear moments, without any pressure term. -/
theorem AffineBalance.shear (h : AffineBalance ν μ p B W) {i j : Fin 3} (hij : i ≠ j) :
    (∫ x, B x i * B x j ∂ν) = -(μ * W i j) := by
  have htest := h.test i j
  simp [stress, hij, integral_neg] at htest
  linarith only [htest]

/-- Equal vertical magnetic energy and equal wall traction force zero total pressure excess. -/
theorem zero_pressure_excess_of_equal_vertical (hB : AffineBalance ν μ p B W)
    (hH : AffineBalance ν μ q H W) (hμ : 0 < μ)
    (hz : (fun x => B x 2 ^ 2) =ᵐ[ν] (fun x => H x 2 ^ 2)) :
    (∫ x, p x - q x ∂ν) = 0 := by
  have h := horizontal_comparison hB hH
  rw [integral_congr_ae hz, sub_self, mul_zero] at h
  have hzprod : (2*μ)*(∫ x, p x - q x ∂ν) = 0 := by linarith only [h]
  exact (mul_eq_zero.mp hzprod).resolve_left (by positivity)

/-- A purely horizontal magnetic correction cannot sustain an integrated positive excess
at identical traction. The statement only needs equality of vertical components. -/
theorem excludes_positive_excess (hB : AffineBalance ν μ p B W) (hH : AffineBalance ν μ q H W)
    (hμ : 0 < μ) (hz : (fun x => B x 2) =ᵐ[ν] (fun x => H x 2)) :
    ¬ 0 < ∫ x, p x - q x ∂ν := by
  rw [zero_pressure_excess_of_equal_vertical hB hH hμ (hz.mono fun x hx => by simp only [hx])]
  exact lt_irrefl _

/-- Under the same vertical-field hypothesis, any one-sided pressure excess vanishes a.e. -/
theorem pressure_eq_of_equal_vertical (hB : AffineBalance ν μ p B W)
    (hH : AffineBalance ν μ q H W) (hμ : 0 < μ) (hp : q ≤ᵐ[ν] p)
    (hz : (fun x => B x 2 ^ 2) =ᵐ[ν] (fun x => H x 2 ^ 2)) : p =ᵐ[ν] q := by
  have hnon : 0 ≤ᵐ[ν] fun x => p x - q x := hp.mono fun _ hx => sub_nonneg.mpr hx
  have h := (integral_eq_zero_iff_of_nonneg_ae hnon (hB.pressure.sub hH.pressure)).mp
    (zero_pressure_excess_of_equal_vertical hB hH hμ hz)
  exact h.mono fun _ hx => sub_eq_zero.mp hx

/-- The exact difference of the two full virials, with no matched-traction assumption. -/
theorem full_comparison (hB : AffineBalance ν μ p B W) (hH : AffineBalance ν μ q H V) :
    6*μ*(∫ x, p x - q x ∂ν) + (∫ x, squareStrength (B x) ∂ν)
      - (∫ x, squareStrength (H x) ∂ν) =
      2*μ*((W 0 0 + W 1 1 + W 2 2) - (V 0 0 + V 1 1 + V 2 2)) := by
  rw [integral_sub hB.pressure hH.pressure]
  linarith only [hB.full, hH.full]

private theorem squareStrength_nonneg (b : Vec3) : 0 ≤ squareStrength b := by
  unfold squareStrength
  positivity

/-- With cut-flux orthogonality, pressure and squared field difference exactly
account for the difference of the full affine wall moments. -/
theorem full_orthogonal_comparison (hB : AffineBalance ν μ p B W)
    (hH : AffineBalance ν μ q H V)
    (orth : (∫ x, (B x - H x) ⬝ᵥ H x ∂ν) = 0) :
    6*μ*(∫ x, p x - q x ∂ν) + (∫ x, squareStrength (B x - H x) ∂ν) =
      2*μ*((W 0 0 + W 1 1 + W 2 2) - (V 0 0 + V 1 1 + V 2 2)) := by
  have hdiff := strength_integrable (F := fun x => B x - H x)
    (fun i => (hB.field i).sub (hH.field i))
  have hp (x : X) : (B x - H x) ⬝ᵥ H x =
      (squareStrength (B x) - squareStrength (H x) - squareStrength (B x - H x))/2 := by
    simp [dotProduct, Fin.sum_univ_three, squareStrength]
    ring
  simp_rw [hp] at orth
  have hi : Integrable (fun x => squareStrength (B x) - squareStrength (H x)) ν :=
    (strength_integrable hB.field).sub (strength_integrable hH.field)
  rw [integral_div, integral_sub hi
    hdiff, integral_sub (strength_integrable hB.field) (strength_integrable hH.field)] at orth
  linarith only [orth, full_comparison hB hH]

/-- Matched wall traction and cut-flux orthogonality force the original field and pressure
almost everywhere if the plasma pressure is at least the reference pressure. -/
theorem full_rigidity (hB : AffineBalance ν μ p B W) (hH : AffineBalance ν μ q H W)
    (hμ : 0 < μ) (hp : q ≤ᵐ[ν] p) (orth : (∫ x, (B x - H x) ⬝ᵥ H x ∂ν) = 0) :
    p =ᵐ[ν] q ∧ B =ᵐ[ν] H := by
  have h := full_orthogonal_comparison hB hH orth
  rw [sub_self, mul_zero] at h
  have hp0 : 0 ≤ᵐ[ν] (fun x => p x - q x) := hp.mono fun _ hx => sub_nonneg.mpr hx
  have hd0 : 0 ≤ᵐ[ν] (fun x => squareStrength (B x - H x)) :=
    Filter.Eventually.of_forall fun _ => squareStrength_nonneg _
  have hmp := integral_nonneg_of_ae hp0
  have hmd := integral_nonneg_of_ae hd0
  have hz := (add_eq_zero_iff_of_nonneg (mul_nonneg (by positivity : 0 ≤ 6*μ) hmp) hmd).mp h
  have hpi := (mul_eq_zero.mp hz.1).resolve_left (by positivity)
  have hpa := (integral_eq_zero_iff_of_nonneg_ae hp0 (hB.pressure.sub hH.pressure)).mp hpi
  have hda := (integral_eq_zero_iff_of_nonneg_ae hd0 (strength_integrable
    (F := fun x => B x - H x) (fun i => (hB.field i).sub (hH.field i)))).mp hz.2
  refine ⟨hpa.mono fun _ hx => sub_eq_zero.mp hx, hda.mono fun x hx => ?_⟩
  have ha : (B x 0-H x 0)^2 + (B x 1-H x 1)^2 + (B x 2-H x 2)^2 = 0 := hx
  have hxy_z := (add_eq_zero_iff_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (sq_nonneg _)).mp ha
  have hx_y := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hxy_z.1
  funext i
  fin_cases i
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx_y.1)
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx_y.2)
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hxy_z.2)

/-- Apply rigidity when cut-domain Green's identity expresses the harmonic pairing
as the potential jump times the toroidal cut-flux difference. The identity is an explicit
geometric input, so callers must establish it for their cut, traces and orientation. -/
theorem full_rigidity_of_cut_flux (hB : AffineBalance ν μ p B W) (hH : AffineBalance ν μ q H W)
    (hμ : 0 < μ) (hp : q ≤ᵐ[ν] p) {jump fluxB fluxH : ℝ}
    (green : (∫ x, (B x - H x) ⬝ᵥ H x ∂ν) = jump * (fluxB - fluxH))
    (matched : fluxB = fluxH) : p =ᵐ[ν] q ∧ B =ᵐ[ν] H := by
  apply full_rigidity hB hH hμ hp
  simpa [matched] using green

/-- Field reversal leaves the complete stress tensor unchanged. Equal wall moments
alone therefore cannot distinguish a nonzero vacuum guide from its opposite. -/
theorem stress_neg_field (μ p : ℝ) (B : Vec3) : stress μ p (-B) = stress μ p B := by
  funext i j
  simp [stress, squareStrength]

/-- Calibration on a nonaxis-aligned field with positive pressure and distinct horizontal
and full boundary work. -/
theorem stress_fixture :
    stress 2 3 ![1, 2, 3] 0 0 + stress 2 3 ![1, 2, 3] 1 1 = 21 ∧
    stress 2 3 ![1, 2, 3] 0 0 + stress 2 3 ![1, 2, 3] 1 1 + stress 2 3 ![1, 2, 3] 2 2 = 25 := by
  norm_num [stress, squareStrength]

end PlasmaLean.Equilibrium.WallVirial
