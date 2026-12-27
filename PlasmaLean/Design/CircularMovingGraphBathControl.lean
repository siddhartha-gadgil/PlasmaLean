/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphEntropyFlux

public import PlasmaLean.Design.CircularMovingGraphBathCurrent
public import PlasmaLean.Design.CircularMovingGraphBathElectric
public import PlasmaLean.Design.CircularMovingGraphBathMoment
public import PlasmaLean.Design.CircularMovingGraphBathStrip

/-! # Electrostatic feedback and finite-pulse transport for supplied kinetic balances -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {b : Account} {L C : ℝ}

/-- The measure here is unnormalized and combines time and position. -/
theorem strip_of_continuity {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n D : Ω → ℝ} {j : Ω → E}
    (pl : 0 < L) (pc : 0 ≤ C) (hn : Integrable n μ) (hD : Integrable D μ)
    (pn : ∀ᵐ x ∂μ, 0 ≤ n x) (pD : ∀ᵐ x ∂μ, 0 ≤ D x)
    (mass : (∫ x, n x ∂μ) ≤ C*L^4)
    (fisher : (∫ x, D x ∂μ) ≤ b.fisher*L^3)
    (current : ∀ᵐ x ∂μ, ‖j x‖^2 ≤ n x * D x)
    (tests : ∀ α : ℝ, 0 < α → α ≤ 1 →
      ∃ (g : Ω → E) (initial final : ℝ), (∀ᵐ x ∂μ, ‖g x‖ ≤ (α*L)⁻¹) ∧
        Integrable (fun x => ⟪g x,j x⟫) μ ∧
        initial-final = -(∫ x, ⟪g x,j x⟫ ∂μ) ∧
        b.number*L^3 ≤ C*α*L^3 + initial-final) :
    Strip b L C := by
  intro α pa small
  obtain ⟨g,i,f,bg,_,bal,layer⟩ := tests α pa small
  have fish : ∀ᵐ x ∂μ, ⟪g x,j x⟫^2 ≤ ‖g x‖^2 * n x * D x := by
    filter_upwards [current] with x h
    rw [mul_assoc,← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (g x) (j x)) 2).trans
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left h (sq_nonneg _))
  obtain ⟨R,_,a,z⟩ := cutoff_loss pa pl pc mass fisher (integral_nonneg_of_ae pD)
    (current_sq (mul_pos pa pl) hn hD pn pD bg fish) bal layer
  exact ⟨R,a,z⟩

theorem boundary_of_poisson {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f m w : X → ℝ} {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : V →L[ℝ] H) (φ : ℝ → V) (j : ℝ → H) (ρ : ℝ → V → ℝ)
    {T : ℝ} (pt : 0 ≤ T) (cj : ContinuousOn j (Icc 0 T))
    (poisson : ∀ t ∈ Icc 0 T, ∀ y, ⟪φ t,y⟫ = ρ t y)
    (balance : ∀ t ∈ Icc 0 T, ∀ y, ρ t y = -⟪∫ s in (0:ℝ)..t, j s,J y⟫)
    (hf : ∀ x, 0 ≤ f x) (hm : ∀ x, 0 < m x)
    (he : Integrable (fun x => entropy (f x) (m x) - m x) μ)
    (hw : Integrable (fun x => w x * f x) μ) (hi : Integrable f μ)
    (hb : Integrable (fun x => Real.exp (w x) * m x) μ)
    (particles : b.number = ∫ x, f x ∂μ)
    (heat : b.heat = ∫ x, w x * f x ∂μ)
    (hot : (∫ x, Real.exp (w x) * m x ∂μ) ≤ C)
    (kinetic : b.relative + b.fisher + (∫ x, entropy (f x) (m x) - m x ∂μ) ≤
      ∫ t in (0:ℝ)..T, ⟪j t,J (φ t)⟫)
    (electric : b.field = ‖φ T‖^2 / 2) : Boundary b C := by
  rw [electric_work J φ j ρ pt cj poisson balance] at electric
  exact boundary_of_work hf hm he hw hi hb particles heat hot kinetic electric

/-- The same dilation threshold works at every pulse prefix satisfying the
balances. The final estimate is uniform in the bulk observable subject
to its exponential moment bound, including restrictions to subregions. -/
theorem retention {d : ℝ} (pc : 0 ≤ C) (pd : 0 < d) (sm : d ≤ 1)
    (large : 2/d^14 ≤ L) (strip : Strip b L C) (h : Boundary b C) :
    b.number ≤ 3*C*d^4 ∧ b.cost ≤ 8*C*d^2 ∧
    ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (f m w : X → ℝ),
      (∀ x, 0 ≤ f x) → (∀ x, 0 < m x) → (∀ x, 0 ≤ w x) →
      Integrable (fun x => entropy (f x) (m x)) μ →
      Integrable (fun x => Real.exp (w x) * (w x)^2 * m x) μ →
      AEStronglyMeasurable (fun x => w x * |f x - m x|) μ →
      (∫ x, entropy (f x) (m x) ∂μ) ≤ b.relative →
      (∫ x, Real.exp (w x) * (w x)^2 * m x ∂μ) ≤ C →
      (∫ x, w x * |f x - m x| ∂μ) ≤ 9*C*d := by
  have sm2 : d^2 ≤ 1 := by nlinarith
  have e : Real.exp (-(d^2)⁻¹) ≤ d^2 := by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    linarith only [Real.add_one_le_exp (d^2)⁻¹]
  have tail : Real.exp (-(2/d^2)) ≤ d^4 := by
    rw [show -(2/d^2) = -(d^2)⁻¹ + -(d^2)⁻¹ by ring,Real.exp_add,
      show d^4 = d^2 * d^2 by ring]
    exact mul_self_le_mul_self (Real.exp_pos _).le e
  have scale : (2/d^2) / (d^4)^3 ≤ L := by
    refine le_trans (le_of_eq ?_) large
    field_simp
  obtain ⟨n,k⟩ := bootstrap pc (by positivity : 0 < d^4) (by nlinarith)
    ((le_div_iff₀ (by positivity)).mpr (by linarith)) tail scale strip h
  have cost : b.cost ≤ 8*C*d^2 := k.trans_eq (by field_simp; ring)
  refine ⟨n,cost,?_⟩
  intro X _ μ f m w hf hm hw he hb hd hr hot
  have a := moment hf hm hw he hb hd pd sm
  apply le_of_mul_le_mul_left _ pd
  unfold Account.cost at cost
  linarith only [cost,b.ph,b.pf,b.pd,hr,a,
    mul_le_mul_of_nonneg_left hot (by positivity : 0 ≤ d^2/2),
    mul_nonneg pc (sq_nonneg d)]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
