module

public import PlasmaLean.Theory.Kinetic.CylindricalDrift
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Escape along a scalar height in a vacuum Littlejohn field

The geometric inputs are a lower bound on the cross-field derivative of a scalar height
and an upper bound on its derivative along the unit field. The kinetic energy and ODE
below are the project's finite-interval Littlejohn model. Multiplication by the actual
charge handles both signs. No magnetic-surface label or cylindrical symmetry is required.
-/

public section
noncomputable section

namespace PlasmaLean.Kinetic.WallEscape

open Fields GCLittlejohn Contract Set
open scoped RealInnerProductSpace

/-- Streaming contribution per unit parallel speed. -/
def streamSlope (B : Space → Space) (W : Space → ℝ) (x : Space) : ℝ :=
  ⟪gradient W x, bhat B x⟫

/-- Geometric projection of the vacuum cross-field drift, including the strength denominator. -/
def driftSlope (B : Space → Space) (W : Space → ℝ) (x : Space) : ℝ :=
  ⟪gradient W x, cross (bhat B x) (gradAbsB B x)⟫ / ‖B x‖ ^ 2

/-- Exact signed derivative of an arbitrary differentiable coordinate on the vacuum ODE. -/
theorem projected_hasDerivAt {B : Space → Space} {W : Space → ℝ}
    {z : ℝ → Space × ℝ} {s m q μ : ℝ}
    (ode : HasDerivAt z (littlejohnVelocity B m q μ (z s)) s)
    (hW : DifferentiableAt ℝ W (z s).1)
    (hn : B (z s).1 ≠ 0) (hB : DifferentiableAt ℝ B (z s).1)
    (hc : curl (fderiv ℝ B (z s).1) = 0) (hq : q ≠ 0) :
    HasDerivAt (fun t => q * W (z t).1)
      (q * (z s).2 * streamSlope B W (z s).1 +
       (m * (z s).2 ^ 2 + μ * ‖B (z s).1‖) * driftSlope B W (z s).1) s := by
  have pos : HasDerivAt (fun t => (z t).1) (littlejohnVelocity B m q μ (z s)).1 s :=
    (ContinuousLinearMap.fst ℝ Space ℝ).hasFDerivAt.comp_hasDerivAt s ode
  have h := (hW.hasGradientAt.hasFDerivAt.comp_hasDerivAt s pos).const_mul q
  convert h using 1 <;> try rfl
  rw [show z s = ((z s).1, (z s).2) from rfl, LabelDrift.velocity_vacuum hn hB hc hq]
  simp only [streamSlope, driftSlope, LabelDrift.drift, bhat,
    InnerProductSpace.toDual_apply_apply, inner_add_right, inner_smul_right]
  field_simp [hq, norm_ne_zero_iff.mpr hn]

/-- Streaming may oppose the drift by at most the charge times the two absolute bounds. -/
theorem signed_rate_lower {q v p A G H g V ε : ℝ}
    (hH : 0 ≤ H) (hA : H ≤ A) (hg : 0 ≤ g) (hG : g ≤ G)
    (hv : |v| ≤ V) (hp : |p| ≤ ε) :
    H * g - |q| * V * ε ≤ q * v * p + A * G := by
  have hv' := (abs_nonneg v).trans hv
  have err : |q * v * p| ≤ |q| * V * ε := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hv (abs_nonneg q)) hp
      (abs_nonneg p) (mul_nonneg (abs_nonneg q) hv')
  have hd := mul_le_mul hA hG hg (hH.trans hA)
  linarith [neg_abs_le (q * v * p)]

/-- The kinetic part of the drift also controls an oppositely signed streaming term.
Completing the square gives a quadratic leakage penalty independent of parallel speed. -/
theorem quadratic_rate_lower {m q v p A G H g ε : ℝ}
    (hm : 0 < m) (hg : 0 < g) (hA : A = H + m * v ^ 2 / 2)
    (hpos : 0 ≤ A) (hG : g ≤ G) (hp : |p| ≤ ε) :
    H * g - (|q| * ε)^2 / (2 * m * g) ≤ q * v * p + A * G := by
  have raw := signed_rate_lower hpos le_rfl hg.le hG (le_refl |v|) hp (q := q)
  have penalty : |q| * |v| * ε - m * v ^ 2 / 2 * g ≤ (|q| * ε)^2 / (2 * m * g) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      (|q| * |v| * ε - m * v ^ 2 / 2 * g) * (2 * m * g) =
          (|q| * ε)^2 - (m * g * |v| - |q| * ε)^2 := by
            rw [← sq_abs v]
            ring
      _ ≤ _ := sub_le_self _ (sq_nonneg _)
  apply le_trans _ raw
  rw [hA]
  linarith

/-- Mean-value residence estimate. Only the heights of the two endpoints enter. -/
theorem residence_of_rate {w rate : ℝ → ℝ} {q T lo hi gap : ℝ}
    (hT : 0 ≤ T) (hgap : 0 < gap)
    (der : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => q * w s) (rate t) t)
    (floor : ∀ t ∈ Icc 0 T, gap ≤ rate t)
    (w0 : w 0 ∈ Icc lo hi) (wT : w T ∈ Icc lo hi) :
    T ≤ |q| * (hi - lo) / gap := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have ht : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have gain := (convex_Icc (0 : ℝ) T).mul_sub_le_image_sub_of_le_deriv
    (fun t h => (der t h).continuousAt.continuousWithinAt)
    (fun t h => (der t (interior_subset h)).differentiableAt.differentiableWithinAt)
    (C := gap) (fun t h => by rw [(der t (interior_subset h)).deriv]; exact floor t (interior_subset h))
    0 h0 T ht hT
  have width : |w T - w 0| ≤ hi - lo := abs_le.mpr
    ⟨by linarith [w0.2, wT.1], by linarith [w0.1, wT.2]⟩
  apply (le_div_iff₀ hgap).mpr
  calc
    T * gap = gap * (T - 0) := by ring
    _ ≤ q * w T - q * w 0 := gain
    _ = q * (w T - w 0) := by ring
    _ ≤ |q * (w T - w 0)| := le_abs_self _
    _ = |q| * |w T - w 0| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left width (abs_nonneg q)

/-- Along a genuine finite Littlejohn orbit, a positive height-rate margin bounds residence.
The speed bound follows from the initial energy, positive mass and nonnegative moment. -/
theorem littlejohn_residence {B : Space → Space} {W : Space → ℝ} {z : ℝ → Space × ℝ}
    {b : GCBirth} {m q T H g ε lo hi : ℝ}
    (hm : 0 < m) (hq : q ≠ 0) (hμ : 0 ≤ b.2.2) (hT : 0 ≤ T)
    (initial : hamiltonian m b.2.2 B b.1 b.2.1 = H)
    (hg : 0 ≤ g) (gap : 0 < H * g - |q| * Real.sqrt (2 * H / m) * ε)
    (orbit : GCBirthOrbitOn B m q b z T)
    (regular : ∀ t ∈ Icc 0 T, B (z t).1 ≠ 0 ∧ DifferentiableAt ℝ B (z t).1 ∧
      curl (fderiv ℝ B (z t).1) = 0)
    (hW : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ W (z t).1)
    (geom : ∀ t ∈ Icc 0 T, g ≤ driftSlope B W (z t).1 ∧ |streamSlope B W (z t).1| ≤ ε)
    (w0 : W (z 0).1 ∈ Icc lo hi) (wT : W (z T).1 ∈ Icc lo hi) :
    T ≤ |q| * (hi - lo) / (H * g - |q| * Real.sqrt (2 * H / m) * ε) := by
  have hH : 0 ≤ H := by
    rw [← initial, hamiltonian]
    positivity
  have energy := CylindricalDrift.hamiltonian_eq_birth hm.ne' orbit
    (fun t ht => (regular t ht).2.1.norm ℝ (regular t ht).1)
  apply residence_of_rate hT gap (w := fun t => W (z t).1)
    (rate := fun t => q * (z t).2 * streamSlope B W (z t).1 +
      (m * (z t).2 ^ 2 + b.2.2 * ‖B (z t).1‖) * driftSlope B W (z t).1) _ _ w0 wT
  · intro t ht
    obtain ⟨hn, hb, hc⟩ := regular t ht
    exact projected_hasDerivAt (orbit.2 t ht) (hW t ht) hn hb hc hq
  · intro t ht
    have e := (energy t ht).trans initial
    rw [hamiltonian] at e
    have hA : H ≤ m * (z t).2 ^ 2 + b.2.2 * ‖B (z t).1‖ := by
      nlinarith [mul_nonneg hm.le (sq_nonneg (z t).2)]
    have hv : |(z t).2| ≤ Real.sqrt (2 * H / m) := by
      apply Real.abs_le_sqrt
      apply (le_div_iff₀ hm).mpr
      nlinarith [mul_nonneg hμ (norm_nonneg (B (z t).1))]
    exact signed_rate_lower hH hA hg (geom t ht).1 hv (geom t ht).2

/-- Positive transverse geometry yields a second residence estimate through its quadratic
kinetic correction. It is stronger for sufficiently small streaming leakage. -/
theorem littlejohn_residence_quadratic {B : Space → Space} {W : Space → ℝ}
    {z : ℝ → Space × ℝ} {b : GCBirth} {m q T H g ε lo hi : ℝ}
    (hm : 0 < m) (hq : q ≠ 0) (hμ : 0 ≤ b.2.2) (hT : 0 ≤ T)
    (initial : hamiltonian m b.2.2 B b.1 b.2.1 = H)
    (hg : 0 < g) (gap : 0 < H * g - (|q| * ε)^2 / (2 * m * g))
    (orbit : GCBirthOrbitOn B m q b z T)
    (regular : ∀ t ∈ Icc 0 T, B (z t).1 ≠ 0 ∧ DifferentiableAt ℝ B (z t).1 ∧
      curl (fderiv ℝ B (z t).1) = 0)
    (hW : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ W (z t).1)
    (geom : ∀ t ∈ Icc 0 T, g ≤ driftSlope B W (z t).1 ∧ |streamSlope B W (z t).1| ≤ ε)
    (w0 : W (z 0).1 ∈ Icc lo hi) (wT : W (z T).1 ∈ Icc lo hi) :
    T ≤ |q| * (hi - lo) / (H * g - (|q| * ε)^2 / (2 * m * g)) := by
  have energy := CylindricalDrift.hamiltonian_eq_birth hm.ne' orbit
    (fun t ht => (regular t ht).2.1.norm ℝ (regular t ht).1)
  apply residence_of_rate hT gap (w := fun t => W (z t).1)
    (rate := fun t => q * (z t).2 * streamSlope B W (z t).1 +
      (m * (z t).2 ^ 2 + b.2.2 * ‖B (z t).1‖) * driftSlope B W (z t).1) _ _ w0 wT
  · intro t ht
    obtain ⟨hn, hb, hc⟩ := regular t ht
    exact projected_hasDerivAt (orbit.2 t ht) (hW t ht) hn hb hc hq
  · intro t ht
    have e := (energy t ht).trans initial
    rw [hamiltonian] at e
    apply quadratic_rate_lower hm hg _ _ (geom t ht).1 (geom t ht).2
    · linarith
    · positivity

/-- A trajectory surviving past the bound has a time outside any region with the certified
height geometry, even if it returns to the region later. -/
theorem exit_before {B : Space → Space} {W : Space → ℝ} {z : ℝ → Space × ℝ}
    {U : Set Space} {b : GCBirth} {m q T H g ε lo hi : ℝ}
    (hm : 0 < m) (hq : q ≠ 0) (hμ : 0 ≤ b.2.2) (hT : 0 ≤ T)
    (initial : hamiltonian m b.2.2 B b.1 b.2.1 = H)
    (hg : 0 ≤ g) (gap : 0 < H * g - |q| * Real.sqrt (2 * H / m) * ε)
    (orbit : GCBirthOrbitOn B m q b z T)
    (regular : ∀ x ∈ U, B x ≠ 0 ∧ DifferentiableAt ℝ B x ∧ curl (fderiv ℝ B x) = 0)
    (hW : ∀ x ∈ U, DifferentiableAt ℝ W x)
    (geom : ∀ x ∈ U, g ≤ driftSlope B W x ∧ |streamSlope B W x| ≤ ε)
    (width : ∀ x ∈ U, W x ∈ Icc lo hi)
    (late : |q| * (hi - lo) / (H * g - |q| * Real.sqrt (2 * H / m) * ε) < T) :
    ∃ t ∈ Icc 0 T, (z t).1 ∉ U := by
  by_contra! stays
  exact (not_le_of_gt late) (littlejohn_residence hm hq hμ hT initial hg gap orbit
    (fun t ht => regular _ (stays t ht)) (fun t ht => hW _ (stays t ht))
    (fun t ht => geom _ (stays t ht)) (width _ (stays 0 ⟨le_rfl, hT⟩))
    (width _ (stays T ⟨hT, le_rfl⟩)))

#print axioms projected_hasDerivAt
#print axioms signed_rate_lower
#print axioms quadratic_rate_lower
#print axioms residence_of_rate
#print axioms littlejohn_residence
#print axioms littlejohn_residence_quadratic
#print axioms exit_before

end PlasmaLean.Kinetic.WallEscape
