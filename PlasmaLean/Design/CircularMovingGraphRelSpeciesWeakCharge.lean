/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpeciesWeakDerivative
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothGradient
public import PlasmaLean.Design.CircularMovingGraphRelMildPath
public import TauCeti.Analysis.ODE.Gronwall.Integrable
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothReal

/-! # Bounded observations and differentiation of mild solutions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight.Species
open Fields Set MeasureTheory Filter Topology
open scoped ENNReal

open MaxwellGroup


open Metric
open scoped NNReal

open Mild



open scoped ComplexConjugate
open Average


theorem gradient_electric (φ ψ : ScalarTest) (x v : Space) :
    inner ℂ (gradients φ ψ x) (electric v) = conj (fderiv ℝ φ x v) := by
  have a : v = v 0 • coord 0 + v 1 • coord 1 + v 2 • coord 2 := by
    ext i
    fin_cases i <;> simp [coord]
  conv_rhs => rw [a]
  simp [gradients,part_apply,PiLp.inner_apply,Fin.sum_univ_succ,electric,
    RCLike.inner_apply,(φ.differentiable x).lineDeriv_eq_fderiv,Complex.real_smul]
  ring

variable (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i)

def chargeTest (φ : ScalarTest) : Probe :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : Phase => q z.2.1 • conj (φ z.1))
    (((continuous_of_discreteTopology : Continuous q).comp continuous_snd.fst).smul
      (Complex.continuous_conj.comp (φ.continuous.comp continuous_fst)))
    (‖q‖ * ‖φ.toBoundedContinuousFunction‖)
    (fun z => by
      rw [norm_smul,RCLike.norm_conj]
      exact mul_le_mul (norm_le_pi_norm q _) (φ.toBoundedContinuousFunction.norm_coe_le_norm _)
        (norm_nonneg _) (norm_nonneg _))

def fluxTest (φ ψ : ScalarTest) : Probe :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : Phase => inner ℂ (gradients φ ψ z.1) (weight m q z.2))
    (((gradients φ ψ).continuous.comp continuous_fst).inner
      ((weight_cont m q pm).comp continuous_snd))
    (‖(gradients φ ψ).toBoundedContinuousFunction‖ * ‖q‖)
    (fun _ => (norm_inner_le_norm _ _).trans (mul_le_mul
      ((gradients φ ψ).toBoundedContinuousFunction.norm_coe_le_norm _)
      (weight_norm m q pm _) (norm_nonneg _) (norm_nonneg _)))

theorem real_smul_inner (v w : Fiber) (a : ℝ) :
    inner ℂ v (a • w) = a • inner ℂ v w := by
  exact map_smul ((innerSL ℂ v).restrictScalars ℝ) a w

theorem flux_current (φ ψ : ScalarTest) (f : Total) :
    probe (fluxTest m q pm φ ψ) f =
      ∫ x, inner ℂ (gradients φ ψ x) (current m q pm f x) := by
  rw [probe_apply,integral_prod _ (probe_int _ _)]
  apply integral_congr_ae
  filter_upwards [current_eq m q pm f,(weighted_int m q pm f).prod_right_ae] with x h i
  rw [h]
  refine Eq.trans ?_ (integral_inner (𝕜:=ℂ) i (gradients φ ψ x))
  apply integral_congr_ae
  filter_upwards with y
  rw [weighted,real_smul_inner]
  rfl

theorem charge_derivative (D H : Field) (φ ψ : ScalarTest) (s : ℝ) (z : Phase) (t : ℝ) :
    HasDerivAt (fun u => chargeTest q φ (run m q pm D H s u z))
      (fluxTest m q pm φ ψ (run m q pm D H s t z)) t := by
  let d := lorentz (q z.2.1) D H (pm z.2.1)
  let x := d.run s t (z.1,z.2.2)
  have h : HasDerivAt (fun u => (d.run s u (z.1,z.2.2)).1) (V (m z.2.1) x.2) t :=
    (ContinuousLinearMap.fst ℝ Space Space).hasFDerivAt.comp_hasDerivAt t
      (d.ode s t (z.1,z.2.2))
  change HasDerivAt (fun u => q z.2.1 • conj (φ (d.run s u (z.1,z.2.2)).1))
    (inner ℂ (gradients φ ψ x.1) (q z.2.1 • electric (V (m z.2.1) x.2))) t
  rw [real_smul_inner,gradient_electric]
  exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    ((φ.differentiable _).hasFDerivAt.comp_hasDerivAt t h)).const_smul (q z.2.1)

theorem regular_const (w : Probe) : RegularProbe (fun _ => w) :=
  ⟨⟨‖w‖,fun _ z => w.norm_coe_le_norm z⟩,fun _ => continuous_const⟩

/-- Charge pairing uses conjugated scalar tests, as in the Maxwell divergence. -/
def charge (f : Total) (φ : ScalarTest) := probe (chargeTest q φ) f

theorem charge_eq (f : Total) (φ : ScalarTest) :
    charge q f φ = ∫ z, f z • (q z.2.1 • conj (φ z.1)) ∂ν := rfl

variable (D H : Field) {t ρ T : ℝ} {F : ℝ → Total → Total} {K : ℝ≥0}
  {x₀ : Total} {f : ℝ → Total}

theorem charge_balance (g : Gain F K T)
    (a : Solves (transport m q pm D H 1) ρ F x₀ T f) (ht : t ∈ Icc 0 T)
    (φ ψ : ScalarTest) :
    charge q (f t) φ = charge q x₀ φ + ∫ s in (0:ℝ)..t,
      charge q (F s (f s)) φ + (∫ x, inner ℂ (gradients φ ψ x) (current m q pm (f s) x))
        - ρ • charge q (f s) φ := by
  simp_rw [← flux_current]
  exact weak_identity m q pm D H g a ht
    (regular_const (chargeTest q φ)) (regular_const (fluxTest m q pm φ ψ))
    (charge_derivative m q pm D H φ ψ)

theorem charge_continuity (g : Gain F K T)
    (a : Solves (transport m q pm D H 1) ρ F x₀ T f) (ht : t ∈ Icc 0 T)
    (φ ψ : ScalarTest)
    (con : ∀ s ∈ Icc 0 T, charge q (F s (f s)) φ = ρ • charge q (f s) φ) :
    charge q (f t) φ = charge q (f 0) φ +
      ∫ s in (0:ℝ)..t, ∫ x, inner ℂ (gradients φ ψ x) (current m q pm (f s) x) := by
  rw [charge_balance m q pm D H g a ht φ ψ,
    a.initial (streaming m q pm D H) (ht.1.trans ht.2)]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  rw [con s (uIcc_subset_Icc ⟨le_rfl,ht.1.trans ht.2⟩ ht hs),add_sub_cancel_left]
