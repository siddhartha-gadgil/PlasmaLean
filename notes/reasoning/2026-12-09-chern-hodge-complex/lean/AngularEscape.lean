module

public import PlasmaLean.Theory.Kinetic.CylindricalDrift
public import PlasmaLean.Theory.Kinetic.GyroNoether
public import PlasmaLean.Theory.Kinetic.GuidingCentre
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Residence in a vacuum field with an angular conjugate

The angular calculation supplies three pointwise facts: the gradient of the conjugate label
is the cross product of the field with the radial direction, the field is tangent to the
sphere, and the radial derivative of its strength is minus the strength divided by radius.
These are inputs here. The velocity and energy are those of the project's static Littlejohn
model. Multiplying the label by the negative charge treats either charge sign simultaneously.
-/

public section
noncomputable section

namespace PlasmaLean.Kinetic.AngularEscape

open Fields GCLittlejohn Contract Set
open scoped RealInnerProductSpace

/-- The signed label rate along the actual Littlejohn ODE, evaluated at one regular point. -/
theorem angular_hasDerivAt {B : Space → Space} {ψ : Space → ℝ}
    {z : ℝ → Space × ℝ} {s m q μ r : ℝ} {e : Space}
    (ode : HasDerivAt z (littlejohnVelocity B m q μ (z s)) s)
    (hψ : DifferentiableAt ℝ ψ (z s).1)
    (hn : B (z s).1 ≠ 0) (hB : DifferentiableAt ℝ B (z s).1)
    (hc : curl (fderiv ℝ B (z s).1) = 0)
    (hgrad : gradient ψ (z s).1 = cross (B (z s).1) e)
    (htan : ⟪e, B (z s).1⟫ = 0)
    (hrad : ⟪e, gradAbsB B (z s).1⟫ = -‖B (z s).1‖ / r)
    (hq : q ≠ 0) (hr : 0 < r) :
    HasDerivAt (fun t => ψ (z t).1)
      (-(m * (z s).2 ^ 2 + μ * ‖B (z s).1‖) / (q * r)) s := by
  have along : ⟪gradient ψ (z s).1, B (z s).1⟫ = 0 := by
    rw [hgrad, real_inner_comm, inner_cross_self]
  have radialPair : ⟪gradAbsB B (z s).1, e⟫ = -‖B (z s).1‖ / r :=
    (real_inner_comm _ _).trans hrad
  have geom : ⟪gradient ψ (z s).1, cross (bhat B (z s).1) (gradAbsB B (z s).1)⟫ =
      ‖B (z s).1‖⁻¹ * (‖B (z s).1‖ ^ 2 * (-‖B (z s).1‖ / r)) := by
    rw [hgrad, bhat, GuidingCentre.cross_smul_left', inner_smul_right,
      inner_cross_cyclic, inner_cross_cyclic (B (z s).1), GuidingCentre.cross_cross_eq,
      real_inner_self_eq_norm_sq, htan, zero_smul, sub_zero, inner_smul_right, radialPair]
  have rate := LabelDrift.label_hasDerivAt ode hψ along
  rw [LabelDrift.rate_vacuum hn hB hc, geom] at rate
  convert rate using 1
  field_simp [norm_ne_zero_iff.mpr hn, hq, hr.ne']

/-- A scalar residence bound from the signed derivative, uniformly for both charge signs. -/
theorem residence_of_signed_derivative {ψ r A : ℝ → ℝ} {q T R H lo hi : ℝ}
    (hq : q ≠ 0) (hT : 0 ≤ T) (hH : 0 < H)
    (radius : ∀ t ∈ Icc 0 T, 0 < r t ∧ r t ≤ R)
    (energy : ∀ t ∈ Icc 0 T, H ≤ A t)
    (rate : ∀ t ∈ Icc 0 T, HasDerivAt ψ (-A t / (q * r t)) t)
    (label : ∀ t ∈ Icc 0 T, ψ t ∈ Icc lo hi) :
    T ≤ |q| * R * (hi - lo) / H := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hlast : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hR : 0 < R := (radius 0 h0).1.trans_le (radius 0 h0).2
  let F := fun t => -q * ψ t
  have speed (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt F (A t / r t) t := by
    have hd := (rate t ht).const_mul (-q)
    have he : -q * (-A t / (q * r t)) = A t / r t := by
      field_simp [hq, (radius t ht).1.ne']
    simpa only [F, he] using hd
  have gain := (convex_Icc (0 : ℝ) T).mul_sub_le_image_sub_of_le_deriv
    (fun t ht => (speed t ht).continuousAt.continuousWithinAt)
    (fun t ht => (speed t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (C := H / R) (fun t ht => by
      have hmem := interior_subset ht
      rw [(speed t hmem).deriv]
      exact (div_le_div_of_nonneg_left hH.le (radius t hmem).1 (radius t hmem).2).trans
        (div_le_div_of_nonneg_right (energy t hmem) (radius t hmem).1.le))
    0 h0 T hlast hT
  have hw : |ψ 0 - ψ T| ≤ hi - lo := abs_le.mpr
    ⟨by linarith [(label 0 h0).1, (label T hlast).2],
     by linarith [(label 0 h0).2, (label T hlast).1]⟩
  have ran : F T - F 0 ≤ |q| * (hi - lo) := calc
    F T - F 0 = q * (ψ 0 - ψ T) := by dsimp [F]; ring
    _ ≤ |q * (ψ 0 - ψ T)| := le_abs_self _
    _ = |q| * |ψ 0 - ψ T| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  rw [sub_zero] at gain
  have aux : H * T / R ≤ |q| * (hi - lo) := by
    calc H * T / R = H / R * T := by ring
         _ ≤ _ := gain.trans ran
  have last := (div_le_iff₀ hR).mp aux
  apply (le_div_iff₀ hH).mpr
  calc T * H = H * T := mul_comm _ _
       _ ≤ _ := last
       _ = _ := by ring

/-- For a partial project orbit, its initial energy bounds the residence time in a compact
label/radius window. The finite-interval Littlejohn conservation law supplies the energy bound. -/
theorem littlejohn_residence {B : Space → Space} {ψ : Space → ℝ} {z : ℝ → Space × ℝ}
    {b : GCBirth} {e : ℝ → Space} {r : ℝ → ℝ} {m q T R lo hi : ℝ}
    (hm : 0 < m) (hq : q ≠ 0) (hT : 0 ≤ T)
    (hH : 0 < hamiltonian m b.2.2 B b.1 b.2.1)
    (orbit : GCBirthOrbitOn B m q b z T)
    (hψ : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ ψ (z t).1)
    (regular : ∀ t ∈ Icc 0 T, B (z t).1 ≠ 0 ∧ DifferentiableAt ℝ B (z t).1 ∧
      curl (fderiv ℝ B (z t).1) = 0)
    (geometry : ∀ t ∈ Icc 0 T, gradient ψ (z t).1 = cross (B (z t).1) (e t) ∧
      ⟪e t, B (z t).1⟫ = 0 ∧ ⟪e t, gradAbsB B (z t).1⟫ = -‖B (z t).1‖ / r t)
    (radius : ∀ t ∈ Icc 0 T, 0 < r t ∧ r t ≤ R)
    (label : ∀ t ∈ Icc 0 T, ψ (z t).1 ∈ Icc lo hi) :
    T ≤ |q| * R * (hi - lo) / hamiltonian m b.2.2 B b.1 b.2.1 := by
  have energy := CylindricalDrift.hamiltonian_eq_birth hm.ne' orbit (fun t ht =>
    (regular t ht).2.1.norm ℝ (regular t ht).1)
  apply residence_of_signed_derivative hq hT hH radius
    (A := fun t => m * (z t).2 ^ 2 + b.2.2 * ‖B (z t).1‖) _ _ label
  · intro t ht
    rw [← energy t ht, hamiltonian]
    nlinarith [mul_nonneg hm.le (sq_nonneg (z t).2)]
  · intro t ht
    obtain ⟨hn, hB, hc⟩ := regular t ht
    obtain ⟨hgrad, htan, hrad⟩ := geometry t ht
    exact angular_hasDerivAt (orbit.2 t ht) (hψ t ht) hn hB hc hgrad htan hrad hq
      (radius t ht).1

#print axioms angular_hasDerivAt
#print axioms residence_of_signed_derivative
#print axioms littlejohn_residence

end PlasmaLean.Kinetic.AngularEscape
