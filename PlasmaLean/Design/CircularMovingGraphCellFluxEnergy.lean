/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCellFluxRegion

/-! # Uniform signed total energy transfer in the angular model -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open MeasureTheory Set

open Filter Topology
open scoped ContDiff

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- Local kinetic plus electric energy. Y may combine species with velocity. -/
def energyDensity (ν : Measure Y) (e : Y → ℝ) (f : X × Y → ℝ) (B : X → ℝ)
    (x : X) : ℝ := (∫ y, e y * f (x,y) ∂ν) + B x

variable {e : Y → ℝ} {f f₀ : X × Y → ℝ} {B : X → ℝ} {Q T H : ℝ}

/-- An estimate on normalized phase-space L¹ with weight 1+e controls
the complete energy discrepancy on every region. The initial electric
energy vanishes for the neutral launch. -/
theorem energy_inventory (pe : ∀ y, 0 ≤ e y)
    (hi : Integrable (fun z => e z.2*f₀ z) (μ.prod ν))
    (hf : Integrable (fun z => e z.2*f z) (μ.prod ν))
    (hb : Integrable B μ) (pb : ∀ x, 0 ≤ B x)
    (ht : (∫ x, B x ∂μ) ≤ T*H)
    (hw : Integrable (fun z => (1+e z.2)*|f z - f₀ z|) (μ.prod ν))
    (bound : (∫ z, (1+e z.2)*|f z - f₀ z| ∂μ.prod ν) ≤ Q) :
    Integrable (energyDensity ν e f B) μ ∧
    ∀ A : Set X, |(∫ x in A, energyDensity ν e f B x ∂μ) -
      (∫ x in A, ∫ y, e y * f₀ (x,y) ∂ν ∂μ)| ≤ Q + T*H := by
  have iu : Integrable (energyDensity ν e f B) μ := hf.integral_prod_left.add hb
  refine ⟨iu,fun A => ?_⟩
  let k := fun x => ∫ y, e y * f₀ (x,y) ∂ν
  have ik : Integrable k μ := hi.integral_prod_left
  rw [← integral_sub iu.integrableOn ik.integrableOn]
  apply abs_integral_le_integral_abs.trans
  apply (setIntegral_le_integral (iu.sub ik).abs
    (Eventually.of_forall fun _ => abs_nonneg _)).trans
  apply le_trans _ (add_le_add bound ht)
  rw [integral_prod _ hw,← integral_add hw.integral_prod_left hb]
  refine integral_mono_ae (iu.sub ik).abs (hw.integral_prod_left.add hb) ?_
  filter_upwards [hf.prod_right_ae,hi.prod_right_ae,hw.prod_right_ae] with x p q r
  simp only [Pi.sub_apply,energyDensity,k]
  rw [add_sub_right_comm]
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (pb x)]
  apply add_le_add _ le_rfl
  rw [← integral_sub p q]
  apply abs_integral_le_integral_abs.trans
  refine integral_mono (p.sub q).abs r ?_
  intro y
  simp only [← mul_sub,abs_mul, abs_of_nonneg (pe y)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)

/-- Signed total transfer between any two times and on any internal
region. The common phase-error bound Q is provided by weighted_launch.
The measures include the fixed volume normalization. -/
theorem energy_transfer {ι : Type*} {f : ι → X × Y → ℝ} {B : ι → X → ℝ}
    (pe : ∀ y, 0 ≤ e y)
    (hi : Integrable (fun z => e z.2*f₀ z) (μ.prod ν))
    (hf : ∀ t, Integrable (fun z => e z.2*f t z) (μ.prod ν))
    (hb : ∀ t, Integrable (B t) μ) (pb : ∀ t x, 0 ≤ B t x)
    (ht : ∀ t, (∫ x, B t x ∂μ) ≤ T*H)
    (hw : ∀ t, Integrable (fun z => (1+e z.2)*|f t z - f₀ z|) (μ.prod ν))
    (bound : ∀ t, (∫ z, (1+e z.2)*|f t z - f₀ z| ∂μ.prod ν) ≤ Q)
    (t₀ t₁ : ι) (A : Set X) :
    |∫ x in A, energyDensity ν e (f t₀) (B t₀) x -
      energyDensity ν e (f t₁) (B t₁) x ∂μ| ≤ 2*(Q+T*H) := by
  have b (t : ι) := energy_inventory pe hi (hf t) (hb t) (pb t) (ht t) (hw t) (bound t)
  rw [integral_sub (b t₀).1.integrableOn (b t₁).1.integrableOn,two_mul]
  exact (abs_sub_le _ (∫ x in A, ∫ y, e y * f₀ (x,y) ∂ν ∂μ) _).trans
    (add_le_add ((b t₀).2 A) ((abs_sub_comm _ _).le.trans ((b t₁).2 A)))

/-- Explicit conversion of the entropy and density-floor estimates to the
signed total flux scale. -/
theorem transfer_rate {a σ C r P J : ℝ} (pa : 1 ≤ a) (pc : 0 ≤ C)
    (pj : 0 ≤ J) (pt : 0 ≤ T) (pp : 0 ≤ P)
    (cost : H ≤ C * (a^2 * σ)) (ph : 0 ≤ H) (small : H ≤ 1)
    (floor : r ≤ a * Real.sqrt σ) :
    2*(J * Real.sqrt H + r*P + T*H) ≤
      2*((J+T)*Real.sqrt C + P) * (a*Real.sqrt σ) := by
  have bh := Real.sqrt_le_sqrt cost
  rw [Real.sqrt_mul pc,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by linarith : 0 ≤ a)] at bh
  have h : H ≤ Real.sqrt H := by
    have t := Real.sqrt_le_one.mpr small
    nlinarith [Real.sqrt_nonneg H,Real.sq_sqrt ph]
  linarith only [mul_le_mul_of_nonneg_left bh pj, mul_le_mul_of_nonneg_left (h.trans bh) pt,
    mul_le_mul_of_nonneg_right floor pp]

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X]

/-- From the entropy bound alone on the kinetic side and the supplied local
weak balance E4 on the flux side, obtain E8 and its uniform signed bound.
The angular model has no bath source. Time indices may range over the
whole pulse. Any smooth bounded indicator approximation works. -/
theorem signed_flux {ι : Type*} {f : ι → X × Y → ℝ} {B : ι → X → ℝ}
    {m p : X × Y → ℝ} {C b r M : ℝ}
    (pH : 0 ≤ H) (sH : H ≤ 1) (pb : 0 < b) (pr : 0 ≤ r)
    (pe : ∀ y, 0 ≤ e y)
    (pf : ∀ t z, 0 ≤ f t z) (pm : ∀ z, 0 < m z)
    (hi : Integrable (fun z => e z.2*f₀ z) (μ.prod ν))
    (hf : ∀ t, Integrable (fun z => e z.2*f t z) (μ.prod ν))
    (hB : ∀ t, Integrable (B t) μ) (pB : ∀ t x, 0 ≤ B t x)
    (ht : ∀ t, (∫ x, B t x ∂μ) ≤ T*H)
    (he : ∀ t, Integrable (fun z => entropy (f t z) (m z)) (μ.prod ν))
    (hb : Integrable (fun z => Real.exp (b*(1+e z.2)) * (b*(1+e z.2))^2 * m z) (μ.prod ν))
    (hd : ∀ t, AEStronglyMeasurable (fun z => (1+e z.2)*|f t z-m z|) (μ.prod ν))
    (hd₀ : ∀ t, AEStronglyMeasurable (fun z => (1+e z.2)*|f t z-f₀ z|) (μ.prod ν))
    (hp : Integrable (fun z => (1+e z.2)*p z) (μ.prod ν))
    (cost : ∀ t, (∫ z, entropy (f t z) (m z) ∂μ.prod ν) ≤ H)
    (ref : (∫ z, Real.exp (b*(1+e z.2))*(b*(1+e z.2))^2*m z ∂μ.prod ν) ≤ C)
    (launch : ∀ z, |m z-f₀ z| ≤ r*p z)
    (profile : (∫ z, (1+e z.2)*p z ∂μ.prod ν) ≤ M)
    (t₀ t₁ : ι) {D A : Set X} {P : X → X}
    (weak : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D →
      -(∫ x, fderiv ℝ φ x (P x) ∂μ) =
      ∫ x, φ x * (energyDensity ν e (f t₀) (B t₀) x -
        energyDensity ν e (f t₁) (B t₁) x) ∂μ)
    (ma : MeasurableSet A) :
    ∃ F : ℝ, |F| ≤ 2*((1+C/2)/b*Real.sqrt H+r*M+T*H) ∧
      ∀ χ : ℕ → X → ℝ,
      (∀ n, ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
        tsupport (χ n) ⊆ D ∧ ∀ x, χ n x ∈ Icc 0 1) →
      (∀ᵐ x ∂μ, Tendsto (fun n => χ n x) atTop (𝓝 (A.indicator (fun _ => (1:ℝ)) x))) →
      Tendsto (fun n => -(∫ x, fderiv ℝ (χ n) x (P x) ∂μ)) atTop (𝓝 F) := by
  have h (t : ι) := weighted_launch (w := fun z => 1+e z.2) pH sH pb pr (pf t) pm
    (fun z => add_nonneg zero_le_one (pe _)) (he t) hb (hd t) (hd₀ t) hp (cost t) ref
    launch profile
  have bound (t : ι) := (h t).2 univ
  simp only [setIntegral_univ] at bound
  refine ⟨_,energy_transfer pe hi hf hB pB ht (fun t => (h t).1) bound t₀ t₁ A,?_⟩
  have i (t : ι) : Integrable (energyDensity ν e (f t) (B t)) μ :=
    (hf t).integral_prod_left.add (hB t)
  intro χ c l
  have key := weak_flux (P := P) (D := D) (i t₀) (i t₁)
    (integrable_zero X ℝ μ) (by
      intro φ a d s
      simpa using weak φ a d s) ma χ c l
  simpa using key

/-- The normalized signed-flux envelope tends to zero for p κ < 1. -/
theorem transfer_decay {τ p κ : ℝ} (pt : 0 < τ) (dur : p*κ < 1) :
    Tendsto (fun L : ℝ => 3*Real.log L * Real.sqrt ((τ*L^p)^κ/L)) atTop (𝓝 0) := by
  have h := (cell_scale_decay pt dur 2).sqrt
  rw [Real.sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hl
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mul_nonneg (by norm_num) (Real.log_nonneg hl))]

/-- The angular rate on a pulse proportional to device size. -/
theorem transfer_linear {τ L : ℝ} (pt : 0 < τ) (pl : 0 < L) :
    3*Real.log L * Real.sqrt ((τ*L)^((4:ℝ)/5)/L) =
    3*τ^((2:ℝ)/5) * Real.log L * L^(-(1:ℝ)/10) := by
  rw [Real.mul_rpow pt.le pl.le, mul_div_assoc,
    (show L^((4:ℝ)/5)/L = L^((4:ℝ)/5-1) by
      rw [Real.rpow_sub pl,Real.rpow_one])]
  rw [Real.sqrt_mul (by positivity),Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,
    ← Real.rpow_mul pt.le,← Real.rpow_mul pl.le]
  norm_num
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
