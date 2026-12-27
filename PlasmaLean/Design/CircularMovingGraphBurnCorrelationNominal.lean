/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnCorrelationAccepted
public import PlasmaLean.Design.CircularMovingGraphBurnBoschSmooth
public import PlasmaLean.Design.CircularMovingGraphBurnSpreadNominal

/-! # Gaussian correlation under independent rotations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace


open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Bosch

theorem Bosch.full_second {c u T : ℝ} {h : ℝ → ℝ}
    (gate : Gate h) (hc : c ∈ Icc 52000 52002)
    (hm : u ∈ Icc 2001 2005) (hT : T ∈ Icc 15 15.01) :
    average T (fun E => rate h c u E ^ 2) ≤ 27 := by
  have p : 0 < T := by linarith [hT.1]
  obtain ⟨b,ok,_,_,s,_⟩ := scalar_sums
  have w := panel_moments (a := node) (m := 128) (n := 1440)
    (kl := fun i => out (b i).l) (ku := fun i => out (b i).u)
    (wl := fun i => out (b i).w) (wu := fun i => out (b i).z)
    one_pos one_pos p hT.2 (rate_continuous gate hc hm) (rate_off gate)
    (by norm_num) (by norm_num [node]) (by norm_num [node]) node_mono (by
      intro i hi
      refine ⟨out_nn _,out_nn _,?_⟩
      intro E he
      obtain ⟨_,k,_,w⟩ := check_sound gate hc hm hT hi he (ok i hi)
      exact ⟨k,w⟩)
  rw [← relative_average one_pos one_pos p (fun E => rate h c u E ^ 2)]
  exact w.2.1.trans (s.trans (by norm_num))

variable {T : ℝ}

/-- Conditional launch bound (R4) with the actual deuterium and tritium masses. -/
theorem nominal_squares (hT : T ∈ Icc 15 15.01) :
    let μ := (window_filter.cut hT).law
    let g := accepted window (rate accept 52002 (reduced D Tm)) D Tm T
    let m := (∫ z, g z ∂μ.prod μ) + 0.00034
    squares μ μ g ≤ 1.000031 * (2*m^2+0.16*(27-m^2)+0.362*(26*m)^2/337.5) := by
  have hc : (52002:ℝ) ∈ Icc 52000 52002 := by norm_num
  have bk := rate_bounded accept_gate hc nominal_reduced
  have r := rate_radial hc nominal_reduced hT
  have w := squares_accepted nominal_mass.hd nominal_mass.ht hT (by norm_num [D,Tm])
    (fun y => (bk y).1) r.1 r.2 (event_energy accept_gate hc nominal_reduced hT).le
    (full_second accept_gate hc nominal_reduced hT)
  have l := event_loss nominal_mass.hd nominal_mass.ht hT
    (rate_continuous accept_gate hc nominal_reduced) bk
  have p : 0 ≤ average T (rate accept 52002 (reduced D Tm)) := by
    rw [← energy_law]
    exact integral_nonneg fun _ => (bk _).1
  intro μ g m
  change _ ≤ m at l
  refine w.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add
  · linarith only [pow_le_pow_left₀ p l 2]
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left l (by norm_num)) 2)
      (by norm_num)) (by norm_num)

theorem nominal_deposit_sharp (hT : T ∈ Icc 15 15.01) {q S τ : ℝ}
    {u v : ℝ → Space → ℝ} {W : ℝ → ℝ} :
    let μ := (window_filter.cut hT).law
    let g := accepted window (rate accept 52002 (reduced D Tm)) D Tm T
    Depletion μ μ q S g u v →
    W 0 = 0 →
    (∀ r ∈ Icc 0 S, HasDerivAt W (spent μ μ q g u v (alphaMean D Tm T A N) r - 4*W r) r) →
    τ ∈ Icc 0 S →
    0.00074*τ ≤ 3500*(∫ r in (0:ℝ)..τ, eventRate μ μ q g u v r) -
      ∫ r in (0:ℝ)..τ, 4*W r := by
  intro μ g d
  exact nominal_deposit hT d (initial_sharp d (nominal_squares hT))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
