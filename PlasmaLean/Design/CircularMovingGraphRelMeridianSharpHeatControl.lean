/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatLagShift

/-! # Terminal control by a neighboring interval or by launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup PhaseMoment
variable {M N D J T ε : ℝ} {d : Calibrated} {par : Parameters}
    {f : ℝ → Space → Cell} {α : Fin 6 → ℝ} {i : Fin 6} {p X g : Space}
    {φ : Weight}

/-- A terminal reading for a single species. -/
def reading (f : ℝ → Space → Cell) (pa : 0 < a) (pr : 0 < R)
    (D T b : ℝ) (α : Fin 6 → ℝ) (g : Space) (i : Fin 6) (z : ℝ) :=
  carrierWeight i * measured f (trial pa pr D T b z α g i) T

/-- The launch estimate suffices near the initial time. At all later
times it suffices to compare with any nearby reading. -/
def Controlled (R h : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ z, F z ≤ 8*sheetArea R*cost + 1 ∨ ∀ w, |z-w| ≤ h → F z ≤ F w + 2

theorem choose_lag {C : ℝ} (pC : 0 ≤ C) :
    ∃ s ∈ Ioc (0:ℝ) 1, C*√s ≤ 1/4 := by
  let t := 1 / (4*(C+1))
  have pt : 0 < t := by unfold t; positivity
  have lt : t ≤ 1 := (div_le_one (by positivity : 0 < 4*(C+1))).mpr (by linarith)
  refine ⟨t^2,⟨by positivity,by nlinarith⟩,?_⟩
  rw [sqrt_sq pt.le]
  unfold t
  rw [←mul_div_assoc]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

theorem control (pa : 0 < a) (pr : 0 < R) (pα : 0 < α i)
    (pM : 0 ≤ M) (pN : 0 ≤ N) (D J : ℝ) :
    ∃ h > (0:ℝ),
      ∀ {d : Calibrated} {par : Parameters} {f : ℝ → Space → Cell}
        {G : Fin 6 → Average.Spacetime → Space → ℝ} {Z : Total}
        {U : MaxwellGroup.State} {H : Space → Space} {Y : ℝ → MaxwellGroup.State}
        {P ε L : ℝ},
      let σ := fun j s => α j / s^3
      WholePulse d par masses (charges ε) σ 10 L P M G Z U H Y →
      Every.Traces d par masses (charges ε) σ 10 L P M G Z U H Y f →
      Spatial.Profiles d par f M N D →
      Measurable H → IntegrableOn H (ball 0 (P+1)) →
      (∀ j, Measurable (σ j)) → Singular L σ →
      (∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 10), Acceleration ε i (fields U H Y s) J) →
      ∀ {ρ : Space → ℝ}, Integrable ρ → (∀ p, 0 ≤ ρ p) →
      (∫ p, ρ p ∂PhaseMoment.cap D) ≤ 4 →
      (∀ᵐ x, ∀ᵐ p, ‖f 0 x (i,p)‖ ≤ ρ p) →
      ∀ {T b : ℝ}, 0 < b → T ∈ Icc (0:ℝ) 10 → ∀ g : Space,
        Controlled R h (reading f pa pr D T b α g i) := by
  obtain ⟨C,pC,j⟩ := comparison pa pr pα pM pN D J
  obtain ⟨s,hs,cs⟩ := choose_lag pC
  obtain ⟨B,pB,k⟩ := lag_shift pa pr pα pM D hs.1
  let h := 1/(2*(B+1))
  have ph : 0 < h := by unfold h; positivity
  have bh : B*h ≤ 1/2 := by
    unfold h
    rw [←mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨h,ph,?_⟩
  intro d par f G Z U H Y P ε L σ w e v mh ih mr sg acc ρ n qp l start T b pb ht g z
  let F := fun r t => measured f (trial pa pr D T b r α g i) t
  have a₀ (t : ℝ) (pt : 0 ≤ t) (q : t ≤ T) (d : T-t ≤ s) (r : ℝ) :
      |F r T - F r t| ≤ 1/4 :=
    (j w e v mh ih mr sg acc pb pt q ht.2 (d.trans hs.2) r g).trans
      ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt d) pC).trans cs)
  by_cases m : T ≤ s
  · left
    have u : |F z 0| ≤ 4*(sheetArea R*cost) := launched v pa pr pb pα n qp l start T z g
    have r : F z T ≤ 4*(sheetArea R*cost) + 1/4 := by
      linarith [le_abs_self (F z 0),(abs_sub_le_iff.mp (a₀ 0 le_rfl ht.1 (by linarith) z)).1]
    have q := add_nonneg (mul_nonneg (show (0:ℝ) ≤ 4 by norm_num)
      (mul_nonneg (sheetArea_nonneg R) cost_nonneg)) (show (0:ℝ) ≤ 1/4 by norm_num)
    exact (mul_le_mul_of_nonneg_left r (weight_pos i)).trans
      ((mul_le_mul_of_nonneg_right (weight_le i) q).trans (by linarith))
  right
  intro y hy
  have u := a₀ (T-s) (by linarith) (by linarith [hs.1]) (by linarith)
  have l : |F z (T-s) - F y (T-s)| ≤ 1/2 :=
    (k v pb (show T-(T-s) = s by ring) z y g).trans ((mul_le_mul_of_nonneg_left hy pB).trans bh)
  have d : F z T - F y T ≤ 1 := by
    linarith [(abs_sub_le_iff.mp (u z)).1,(abs_sub_le_iff.mp (u y)).2,(abs_sub_le_iff.mp l).1]
  change carrierWeight i * F z T ≤ carrierWeight i * F y T + 2
  rw [← sub_le_iff_le_add',←mul_sub]
  exact (mul_le_of_le_one_right (weight_pos i) d).trans (weight_le i)


end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
