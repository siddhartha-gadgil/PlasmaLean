/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpeciesSupportMild
public import PlasmaLean.Design.CircularMovingGraphRelMildPath
public import TauCeti.Analysis.ODE.Gronwall.Integrable
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothReal

/-! # Electric work and the momentum cone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight.Species
open Fields Set MeasureTheory Filter Topology
open scoped ENNReal

open MaxwellGroup


open Metric
open scoped NNReal

open Average
open scoped RealInnerProductSpace
open Collision

variable {s t T : ℝ} {g : ℝ → ℝ}

theorem integrated_work {m q : ℝ} (D B : Field) (hm : 0 < m) (c : Continuous g)
    (bound : ∀ r ∈ Icc s t, ∀ y, |q| * ‖D.val r y‖ ≤ g r)
    (h : s ≤ t) (x : Point) :
    ‖((lorentz q D B hm).run s t x).2‖ - ‖x.2‖ ≤ ∫ r in s..t, g r := by
  let d := lorentz q D B hm
  let p := fun u => (d.run s u x).2
  have b : ∀ δ : ℝ, 0 < δ → H δ (p t) - H δ (p s) ≤ ∫ r in s..t, g r := by
    intro δ pd
    let f (u : ℝ) := H δ (p u) - ∫ r in s..u, g r
    let e (r : ℝ) := 2*(q*⟪p r,D.val r (d.run s r x).1⟫)/(2*H δ (p r))
    have w (r : ℝ) : HasDerivAt f (e r - g r) r :=
      (((work q D B hm s r x).const_add (δ^2)).sqrt (by positivity)).sub
        (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable ..)
          c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt)
    have neg (r : ℝ) (hr : r ∈ interior (Icc s t)) : deriv f r ≤ 0 := by
      rw [(w r).deriv,sub_nonpos]
      have pos := pd.trans_le (energy_mass δ (p r))
      refine (le_abs_self _).trans (le_trans ?_
        (bound r (interior_subset hr) (d.run s r x).1))
      unfold e
      rw [abs_div,abs_of_pos (by positivity : 0 < 2*H δ (p r)),
        abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by positivity)]
      have u := (abs_real_inner_le_norm _ (D.val r (d.run s r x).1)).trans
        (mul_le_mul_of_nonneg_right (energy_norm δ (p r)) (norm_nonneg _))
      linarith [mul_le_mul_of_nonneg_left u (abs_nonneg q)]
    have a := antitoneOn_of_deriv_nonpos (convex_Icc s t)
      (fun r _ => (w r).continuousAt.continuousWithinAt)
      (fun r _ => (w r).differentiableAt.differentiableWithinAt) neg
      (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
    simp only [f,intervalIntegral.integral_same,sub_zero] at a
    linarith
  have u : Continuous (fun δ => H δ (p t) - H δ (p s)) := by unfold H; fun_prop
  have a := le_of_tendsto (u.continuousWithinAt (s := Ioi 0) (x := 0))
    (show ∀ᶠ δ in 𝓝[>] (0:ℝ), H δ (p t)-H δ (p s) ≤ ∫ r in s..t, g r from
      (eventually_mem_nhdsWithin).mono b)
  simpa [p,H,d] using a

def radius (P : ℝ) (g : ℝ → ℝ) (t : ℝ) := P + ∫ r in (0:ℝ)..t, g r

theorem radius_cont (P : ℝ) (c : Continuous g) : Continuous (radius P g) :=
  continuous_iff_continuousAt.mpr fun _ =>
    continuousAt_const.add (intervalIntegral.integral_hasDerivAt_right
      (c.intervalIntegrable ..) c.stronglyMeasurable.stronglyMeasurableAtFilter
        c.continuousAt).continuousAt

def boost (q : Fin 6 → ℝ) (D : Field) (T : ℝ) (g : ℝ → ℝ) :=
  ∀ r ∈ Icc 0 T, ∀ y, ‖q‖ * ‖D.val r y‖ ≤ g r

variable (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (D B : Field) (P : ℝ)

theorem radius_mono (b : boost q D T g) (h : 0 ≤ t) (u : t ≤ T) : P ≤ radius P g t := by
  refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg h ?_)
  intro r hr
  exact (by positivity : 0 ≤ ‖q‖ * ‖D.val r 0‖).trans (b r ⟨hr.1,hr.2.trans u⟩ _)

theorem radius_flight (c : Continuous g) (b : boost q D T g)
    (ps : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T)
    (z : Phase) (small : ‖z.2.2‖ ≤ radius P g s) :
    ‖(run m q pm D B s t z).2.2‖ ≤ radius P g t := by
  have k : |q z.2.1| ≤ ‖q‖ := norm_le_pi_norm q _
  have u := integrated_work (q:=q z.2.1) D B (pm z.2.1) c
    (fun r hr y => (mul_le_mul_of_nonneg_right k (norm_nonneg _)).trans
      (b r ⟨ps.trans hr.1,hr.2.trans ht⟩ y)) st (z.1,z.2.2)
  unfold radius at *
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable (μ:=volume) 0 s) (c.intervalIntegrable s t)]
  simp only [run] at *
  linarith
