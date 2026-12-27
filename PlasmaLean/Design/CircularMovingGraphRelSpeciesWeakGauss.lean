/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpeciesWeakCharge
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


variable (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (D H : Field)
  {t ρ T : ℝ} {F : ℝ → Total → Total} {K : ℝ≥0} {x₀ : Total} {f : ℝ → Total}

def density (w : Total) (x : Space) := ∫ y, w (x,y) * q y.1 ∂μ

theorem charge_density (w : Total) (φ : ScalarTest) :
    charge q w φ = ∫ x, density q w x • conj (φ x) := by
  rw [charge,probe_apply,integral_prod _ (probe_int _ _)]
  apply integral_congr_ae
  filter_upwards [(L1.integrable_coeFn w).prod_right_ae] with x i
  have h : Integrable (fun y : Momentum => w (x,y) * q y.1) μ := by
    refine (i.norm.mul_const ‖q‖).mono' (i.aestronglyMeasurable.mul
      (((continuous_of_discreteTopology : Continuous q).comp continuous_fst).aestronglyMeasurable)) ?_
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
  unfold density
  rw [← integral_smul_const]
  apply integral_congr_ae
  filter_upwards with y
  rw [mul_smul]
  rfl

theorem charge_source {w v : Total}
    (e : ∀ᵐ x, density q w x = ρ * density q v x) (φ : ScalarTest) :
    charge q w φ = ρ • charge q v φ := by
  rw [charge_density,charge_density,← integral_smul]
  apply integral_congr_ae
  filter_upwards [e] with x h
  rw [h,mul_smul]

theorem gauss (k : MaxwellGroup.Kernel) (p : 0 ≤ T) (u : MaxwellGroup.State)
    (J : Currents T) (x : History T)
    (e : ∀ t : Window T, x t = forced u (extend p (k.drive J)) t.val)
    (init : ∀ φ ψ : ScalarTest, ∀ h : HasCompactSupport (⇑φ), HasCompactSupport (⇑ψ) →
      divergence u φ ψ = charge q x₀ (k.mollify φ h))
    (g : Gain F K T) (a : Solves (transport m q pm D H 1) ρ F x₀ T f)
    (con : ∀ s ∈ Icc 0 T, ∀ᵐ y, density q (F s (f s)) y = ρ * density q (f s) y)
    (j : ∀ t : Window T, J t = current m q pm (f t.val))
    (t : Window T) (φ ψ : ScalarTest) (h : HasCompactSupport (⇑φ))
    (i : HasCompactSupport (⇑ψ)) :
    divergence (x t) φ ψ = charge q (f t.val) (k.mollify φ h) := by
  apply k.coupled_gauss p u J x e (fun s => charge q (f s)) _ _ t φ ψ h i
  · rw [a.initial (streaming m q pm D H) p]
    exact init
  intro t φ ψ _ _
  rw [charge_continuity m q pm D H g a t.property φ ψ
    (fun s hs => charge_source q (con s hs) φ)]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' := uIcc_subset_Icc ⟨le_rfl,p⟩ t.property hs
  dsimp only
  rw [j,show (projIcc 0 T p s).val = s from congrArg Subtype.val (projIcc_of_mem p hs')]
