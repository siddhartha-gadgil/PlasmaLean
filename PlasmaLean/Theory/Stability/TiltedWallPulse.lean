/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Finite sheet conductance and a passive wall pulse

The wall state is the tangential vector potential projected away from surface
gradients, retaining the harmonic circuit components. A static penalty on its
squared norm recovers a positive interface trace margin. The physical energy
loses at least the Ohmic power. Adding a second copy of the penalty gives a
positive energy and an all-prefix comparison by an integrating factor.
The inputs describe a differentiable solution with no incremental source
work. No mode decomposition or initial eigenmode assumption is used.
-/

public section
noncomputable section

namespace PlasmaLean.Stability.TiltedWallPulse

open Set
open scoped RealInnerProductSpace

/-- Converting an ideal-trace gap and a bound on the vacuum cross term to a
finite wall penalty. The coefficient L includes the inverse permeability. -/
theorem wall_penalty_of_transfer {x y K g a L : ℝ} (ha : a < g)
    (h : g * x ^ 2 - 2 * L * x * y ≤ K) :
    a * x ^ 2 ≤ K + L ^ 2 / (g - a) * y ^ 2 := by
  have hd : 0 < g - a := sub_pos.mpr ha
  have hboth := mul_le_mul_of_nonneg_right h hd.le
  have hsq := sq_nonneg ((g - a) * x - L * y)
  have hcross : a * x ^ 2 - K ≤ L ^ 2 * y ^ 2 / (g - a) := by
    apply (le_div_iff₀ hd).mpr
    nlinarith only [hboth,hsq]
  rw [div_mul_eq_mul_div]
  linarith only [hcross]

/-- Cauchy–Schwarz and completing a square bound the power injected by the
auxiliary penalty in terms of the wall state alone. -/
theorem joule_penalty_bound {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (y v : Y) {C σ : ℝ} (hC : 0 ≤ C) (hσ : 0 < σ) :
    -σ * ‖v‖ ^ 2 + 2 * C * ⟪y,v⟫ ≤ (C * ‖y‖) ^ 2 / σ := by
  apply (le_div_iff₀ hσ).mpr
  have hpair := mul_le_mul_of_nonneg_left (real_inner_le_norm y v)
    (by positivity : 0 ≤ 2 * C * σ)
  nlinarith only [hpair, sq_nonneg (σ * ‖v‖ - C * ‖y‖)]

/-- Scalar integrating-factor comparison on the actual closed time interval.
Only interior derivatives and continuous endpoint limits are needed. -/
theorem energy_comparison {F dF : ℝ → ℝ} {k T : ℝ}
    (hF : ContinuousOn F (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt F (dF t) t)
    (hle : ∀ t ∈ Ioo 0 T, dF t ≤ k * F t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    F t ≤ F 0 * Real.exp (k * t) := by
  let w (u : ℝ) := Real.exp (-k * u)
  have dw (u : ℝ) : HasDerivAt w (w u * (-k)) u := by
    simpa [w] using ((hasDerivAt_id u).const_mul (-k)).exp
  have mono : AntitoneOn (fun u => F u * w u) (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun u => dF u * w u + F u * (w u * (-k)))
      (convex_Icc 0 T) (hF.mul (fun u _ => (dw u).continuousAt.continuousWithinAt))
    · intro u hu
      rw [interior_Icc] at hu
      exact ((hd u hu).mul (dw u)).hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have he := mul_le_mul_of_nonneg_right (hle u hu) (Real.exp_pos (-k * u)).le
      change dF u * w u ≤ k * F u * w u at he
      linarith only [he]
  have h := mono (show 0 ∈ Icc 0 T from ⟨le_rfl, ht.1.trans ht.2⟩) ht ht.1
  simpa [w, neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos (k * t))] using h

variable (Y Z : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [NormedAddCommGroup Z]

/-- A regular, possibly multimode passive evolution with a static trace penalty.
Twice the potential is bounded above by twice the physical energy because
kinetic energy is nonnegative. -/
structure Pulse (T a C σ : ℝ) where
  /-- Interface displacement, e.g. in surface L². -/
  trace : ℝ → Z
  /-- Projected vector potential on the passive liner. -/
  flux : ℝ → Y
  /-- Wall flux derivative, equal up to sign to the solenoidal electric field. -/
  fluxRate : ℝ → Y
  /-- Actual kinetic plus potential energy, possibly indefinite. -/
  energy : ℝ → ℝ
  /-- Its physical time derivative. -/
  power : ℝ → ℝ
  /-- Twice the physical potential energy. -/
  twicePotential : ℝ → ℝ
  /-- Continuous time trace of the wall state. -/
  flux_cont : ContinuousOn flux (Icc 0 T)
  /-- Continuous time trace of the energy. -/
  energy_cont : ContinuousOn energy (Icc 0 T)
  /-- Physical evolution of wall flux in the pulse interior. -/
  flux_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt flux (fluxRate t) t
  /-- The physical power differentiates the energy. -/
  energy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt energy (power t) t
  /-- No positive source work and Ohmic power loss in the passive sheet. -/
  passive : ∀ t ∈ Ioo 0 T, power t ≤ -σ * ‖fluxRate t‖ ^ 2
  /-- Positive kinetic energy. -/
  potential_le : ∀ t ∈ Icc 0 T, twicePotential t ≤ 2 * energy t
  /-- The static penalty certificate for the fixed geometry and flux ensemble. -/
  penalty : ∀ t ∈ Icc 0 T, a * ‖trace t‖ ^ 2 ≤ twicePotential t + C * ‖flux t‖ ^ 2

variable {Y Z} {T a C σ : ℝ}

/-- Augmented energy includes the complete wall launch state. -/
def Pulse.reserve (P : Pulse Y Z T a C σ) (t : ℝ) : ℝ := P.energy t + C * ‖P.flux t‖ ^ 2

/-- The static gap controls both the interface trace and the independent wall state. -/
theorem Pulse.reserve_controls (P : Pulse Y Z T a C σ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    a * ‖P.trace t‖ ^ 2 + C * ‖P.flux t‖ ^ 2 ≤ 2 * P.reserve t := by
  unfold reserve
  linarith [P.potential_le t ht, P.penalty t ht]

/-- Finite sheet conductance bounds the augmented energy at each time. -/
theorem Pulse.reserve_growth (P : Pulse Y Z T a C σ) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hσ : 0 < σ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    P.reserve t ≤ P.reserve 0 * Real.exp ((2 * C / σ) * t) := by
  apply energy_comparison (F := P.reserve) (k := 2 * C / σ)
    (dF := fun u => P.power u + C * (2 * ⟪P.flux u,P.fluxRate u⟫))
    (P.energy_cont.add (continuousOn_const.mul (P.flux_cont.norm.pow 2))) _ _ ht
  · intro u hu
    exact (P.energy_deriv u hu).add ((P.flux_deriv u hu).norm_sq.const_mul C)
  · intro u hu
    have hm := P.reserve_controls (Ioo_subset_Icc_self hu)
    have hwall : C * ‖P.flux u‖ ^ 2 ≤ 2 * P.reserve u := by
      linarith [mul_nonneg ha (sq_nonneg ‖P.trace u‖)]
    have h1 := joule_penalty_bound (P.flux u) (P.fluxRate u) hC hσ
    have h2 := P.passive u hu
    have h3 := mul_le_mul_of_nonneg_left hwall (div_nonneg hC hσ.le)
    calc
      _ ≤ (C * ‖P.flux u‖) ^ 2 / σ := by linarith only [h1,h2]
      _ ≤ _ := by convert h3 using 1 <;> ring

/-- Every regular launch with the indicated reserve has a path-independent
trace-amplitude bound. The product C t / σ is dimensionless. -/
theorem Pulse.trace_growth_of_launch (P : Pulse Y Z T a C σ) (ha : 0 < a) (hC : 0 ≤ C)
    (hσ : 0 < σ) {launch : ℝ} (hlaunch : 0 ≤ launch)
    (hbudget : 2 * P.reserve 0 ≤ a * launch ^ 2) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖P.trace t‖ ≤ launch * Real.exp (C * t / σ) := by
  have h := P.reserve_growth ha.le hC hσ ht
  have ht0 := P.reserve_controls ht
  have hex : Real.exp ((2 * C / σ) * t) = (Real.exp (C * t / σ)) ^ 2 := by
    rw [show 2 * C / σ * t = C * t / σ + C * t / σ by ring, Real.exp_add, sq]
  rw [hex] at h
  have hb := mul_le_mul_of_nonneg_right hbudget (sq_nonneg (Real.exp (C * t / σ)))
  have hs : a * ‖P.trace t‖ ^ 2 ≤ a * (launch * Real.exp (C * t / σ)) ^ 2 := by
    nlinarith only [ht0,h,hb,mul_nonneg hC (sq_nonneg ‖P.flux t‖)]
  have hsq := (mul_le_mul_iff_right₀ ha).mp hs
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hlaunch (Real.exp_pos _).le)).mp hsq

/-- A sufficient sheet-conductance budget for every prefix of a given pulse.
Equivalently σ ≥ C T / log(cap/launch) when cap exceeds launch. -/
theorem Pulse.all_prefixes_of_sheet_conductance (P : Pulse Y Z T a C σ)
    (ha : 0 < a) (hC : 0 ≤ C) (hσ : 0 < σ) {launch cap : ℝ}
    (hlaunch : 0 < launch) (hcap : 0 < cap) (hbudget : 2 * P.reserve 0 ≤ a * launch ^ 2)
    (hcond : C * T ≤ σ * Real.log (cap / launch)) :
    ∀ t ∈ Icc 0 T, ‖P.trace t‖ ≤ cap := by
  intro t ht
  have hx : C * t / σ ≤ Real.log (cap / launch) := by
    apply (div_le_iff₀ hσ).mpr
    exact (mul_le_mul_of_nonneg_left ht.2 hC).trans (by simpa only [mul_comm σ] using hcond)
  have he : Real.exp (C * t / σ) ≤ cap / launch :=
    (Real.le_log_iff_exp_le (div_pos hcap hlaunch)).mp hx
  exact (P.trace_growth_of_launch ha hC hσ hlaunch.le hbudget ht).trans
    (by simpa only [mul_comm launch] using (le_div_iff₀ hlaunch).mp he)

end PlasmaLean.Stability.TiltedWallPulse
