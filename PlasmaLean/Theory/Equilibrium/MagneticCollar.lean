/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Equilibrium.WallVirial
public import PlasmaLean.Theory.Fields.FormBridges
public import PlasmaLean.Theory.Fields.CurlProduct
public import PlasmaLean.Theory.Kinetic.GuidingCentreLittlejohn

/-!
# Local magnetic layers and their global wall work

A curl correction supported in a collar preserves the solenoidal constraint
and leaves a protected open interior intact. Its boundary trace still has to
supply the horizontal virial of the entire toroidal device. The two wall
loads investigated here multiply the vacuum traction or add a constant
normal pressure. Only the second contributes the usual uniform pressure
work in a nearly horizontal vacuum field.
-/

public section
noncomputable section
namespace PlasmaLean.Equilibrium.MagneticCollar

open Fields Vacuum WallVirial MeasureTheory Set Filter
open scoped Topology

/-- One magnetic vector potential confined by a scalar cutoff. -/
@[expose] def corrected (H A : Space → Space) (χ : Space → ℝ) (x : Space) : Space :=
  H x + curl (fderiv ℝ (fun y => χ y • A y) x)

/-- The curl correction adds no magnetic divergence. -/
theorem corrected_div {H A : Space → Space} {χ : Space → ℝ} {x : Space}
    (hH : DifferentiableAt ℝ H x) (hA : ContDiffAt ℝ 2 (fun y => χ y • A y) x) :
    fieldDiv (corrected H A χ) x = fieldDiv H x := by
  let V := fun y => χ y • A y
  have hder : DifferentiableAt ℝ (fderiv ℝ V) x :=
    (hA.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hC : DifferentiableAt ℝ (fun y => curl (fderiv ℝ V y)) x :=
    curlCLM.differentiableAt.comp x hder
  change divOp (fderiv ℝ (H + fun y => curl (fderiv ℝ V y)) x) = _
  rw [(hH.hasFDerivAt.add hC.hasFDerivAt).fderiv,
    Forms.divOp_eq_divergence, fieldDiv, Forms.divOp_eq_divergence]
  have zero := Kinetic.GCLittlejohn.divergence_curl hA
  change divergenceCLM (_ + _) = divergenceCLM _
  rw [map_add]
  exact add_eq_left.mpr zero

/-- On a plateau of the cutoff the trace of the correction equals its constant
value times the primitive's curl. The zero plateau protects every interior orbit. -/
theorem corrected_plateau {H A : Space → Space} {χ : Space → ℝ} {x : Space} {c : ℝ}
    (hχ : χ =ᶠ[𝓝 x] fun _ => c) (hA : DifferentiableAt ℝ A x) :
    corrected H A χ x = H x + c • curl (fderiv ℝ A x) := by
  have equal : (fun y => χ y • A y) =ᶠ[𝓝 x] fun y => c • A y :=
    hχ.mono fun y hy => congrArg (fun z : ℝ => z • A y) hy
  rw [corrected, equal.fderiv_eq, curl_fderiv_const_smul c hA]

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {μ : ℝ}
  {p : X → ℝ} {B H : X → Vec3} {W V : Fin 3 → Fin 3 → ℝ}

/-- A constant multiple of the vacuum wall field squares its horizontal traction
moment at zero edge pressure. The actual interior is otherwise unrestricted.
Here k already denotes the squared field multiple. -/
theorem proportional_wall_ceiling (plasma : AffineBalance ν μ p B W)
    (vac : AffineBalance ν μ (fun _ => 0) H V) {k : ℝ}
    (wall : W 0 0 + W 1 1 = k * (V 0 0 + V 1 1)) :
    2 * μ * (∫ x, p x ∂ν) ≤ k * ∫ x, H x 2 ^ 2 ∂ν := by
  have ha := plasma.horizontal
  have hv := vac.horizontal
  simp only [integral_zero, mul_zero, zero_add] at hv
  rw [wall] at ha
  linarith only [ha, congrArg (k * ·) hv, integral_nonneg (μ := ν) fun x => sq_nonneg (B x 2)]

/-- Adding a uniform normal traction q contributes exactly 2q times volume to
the horizontal wall moment by Gauss's theorem. This gives the residual condition
on vertical magnetic energies for an equilibrium with such a wall load. -/
theorem additive_wall_balance (plasma : AffineBalance ν μ p B W)
    (vac : AffineBalance ν μ (fun _ => 0) H V) {q vol : ℝ}
    (wall : W 0 0 + W 1 1 = V 0 0 + V 1 1 + 2 * q * vol) :
    2 * μ * ((∫ x, p x ∂ν) - q * vol) =
      (∫ x, H x 2 ^ 2 ∂ν) - ∫ x, B x 2 ^ 2 ∂ν := by
  have ha := plasma.horizontal
  have hv := vac.horizontal
  simp only [integral_zero, mul_zero, zero_add] at hv
  rw [wall] at ha
  linarith only [ha, hv]

/-- A single adjustable boundary direction can cancel a negative horizontal
work deficit when its squared coefficient is positive. The smaller required
amplitude is bounded independently of the mixed term b. -/
theorem exists_wall_adjustment {a b d : ℝ} (ha : 0 < a) (hd : d < 0) :
    ∃ t : ℝ, a * t ^ 2 + b * t + d = 0 ∧ |t| ≤ Real.sqrt (-d / a) := by
  let r := Real.sqrt (-d / a)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : a * r ^ 2 + d = 0 := by
    have sq := Real.sq_sqrt (div_nonneg (neg_nonneg.mpr hd.le) ha.le)
    have eq := (eq_div_iff ha.ne').mp sq
    change a * Real.sqrt (-d / a) ^ 2 + d = 0
    linarith only [eq]
  let F := fun s : ℝ => a * s ^ 2 + |b| * s + d
  have bracket : (0 : ℝ) ∈ Icc (F 0) (F r) :=
    ⟨by simpa [F] using hd.le, by dsimp [F]; linarith only [hs, mul_nonneg (abs_nonneg b) hr]⟩
  obtain ⟨s, hsr, zero⟩ := intermediate_value_Icc hr (f := F) (by dsimp [F]; fun_prop) bracket
  change a * s ^ 2 + |b| * s + d = 0 at zero
  rcases le_total 0 b with pos | neg
  · refine ⟨s, ?_, ?_⟩
    · simpa only [abs_of_nonneg pos] using zero
    · simpa only [abs_of_nonneg hsr.1] using hsr.2
  · refine ⟨-s, ?_, ?_⟩
    · rw [abs_of_nonpos neg] at zero
      linarith only [zero]
    · simpa only [abs_neg, abs_of_nonneg hsr.1] using hsr.2

/-- One field perturbation changes each wall-work defect quadratically. A
pressure bump of amplitude s changes the two horizontal tests together by
twice its effect on the vertical test. Both defects can be made zero, with
a field-amplitude bound independent of the mixed coefficients. -/
theorem simultaneous_wall_adjustment (a b d A B D : ℝ) {response : ℝ}
    (pos : 0 < a - 2 * A) (deficit : d - 2 * D < 0) (hr : 0 < response) :
    ∃ t s : ℝ, a * t ^ 2 + b * t + d = 2 * response * s ∧
      A * t ^ 2 + B * t + D = response * s ∧
      |t| ≤ Real.sqrt (-(d - 2 * D) / (a - 2 * A)) := by
  obtain ⟨t, zero, size⟩ := exists_wall_adjustment (b := b - 2 * B) pos deficit
  let s := (A * t ^ 2 + B * t + D) / response
  have vert : response * s = A * t ^ 2 + B * t + D := by
    dsimp [s]
    field_simp
  exact ⟨t, s, by linarith only [zero, vert], vert.symm, size⟩

/-- A physical tensor defect invariant under a non-half-turn about the vertical
axis and a half-turn about a horizontal axis vanishes once its horizontal trace
and vertical entry vanish. This includes nonsymmetric wall-moment matrices. -/
theorem dihedral_affine_zero (M : Matrix (Fin 3) (Fin 3) ℝ) {c s : ℝ} (hs : s ≠ 0)
    (rot : M * !![c, -s, 0; s, c, 0; 0, 0, 1] = !![c, -s, 0; s, c, 0; 0, 0, 1] * M)
    (turn : M * !![1, 0, 0; 0, -1, 0; 0, 0, -1] = !![1, 0, 0; 0, -1, 0; 0, 0, -1] * M)
    (horiz : M 0 0 + M 1 1 = 0) (vert : M 2 2 = 0) : M = 0 := by
  have half (i j : Fin 3) := congrFun (congrFun turn i) j
  have spin (i j : Fin 3) := congrFun (congrFun rot i) j
  have z01 := half 0 1
  have z10 := half 1 0
  have z02 := half 0 2
  have z20 := half 2 0
  norm_num [Matrix.mul_apply, Fin.sum_univ_three] at z01 z10 z02 z20
  have h01 : M 0 1 = 0 := by linarith only [z01]
  have h10 : M 1 0 = 0 := by linarith only [z10]
  have h02 : M 0 2 = 0 := by linarith only [z02]
  have h20 : M 2 0 = 0 := by linarith only [z20]
  have eq := spin 0 1
  have z12 := spin 0 2
  have z21 := spin 2 0
  simp only [Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one, Fin.sum_univ_three,
    mul_neg, h01, zero_mul, add_zero, h02, Matrix.cons_val, mul_zero, neg_mul, zero_add,
    neg_inj, mul_one, zero_eq_neg, mul_eq_zero, h20, h10] at eq z12 z21
  have prod : s * (M 0 0 - M 1 1) = 0 := by linarith only [eq]
  have same := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left hs)
  have h00 : M 0 0 = 0 := by linarith only [same, horiz]
  have h11 : M 1 1 = 0 := by linarith only [same, horiz]
  have h12 : M 1 2 = 0 := by rcases z12 with h | h <;> simp_all
  have h21 : M 2 1 = 0 := by rcases z21 with h | h <;> simp_all
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all

end PlasmaLean.Equilibrium.MagneticCollar
