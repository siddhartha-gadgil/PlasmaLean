/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarMatter

/-! # Exact projection of the Maxwell source and the local charge density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Bath.Burn.Rel Bath.Burn.Rel.Flight Bath.Burn.Rel.Flight.Species
open Bath.Burn.Rel.Kernel.Local.Reaction
open Bath.Burn.Rel.Mild
open Average (V)
open Metric
open scoped ENNReal
namespace Kinetic

variable {e L : ℝ} {u : Cell}

theorem cell_nonneg {f : Fin 6 → Space → ℝ} (h : ∀ i y, 0 ≤ f i y) (L : ℝ) :
    ∀ᵐ y ∂Species.μ, 0 ≤ cellOf L f y := by
  unfold cellOf
  split
  · rename_i a
    filter_upwards [a.coeFn_toL1] with y d
    rw [d,crop]
    exact indicator_nonneg (fun z _ => h z.1 z.2) _
  filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with y a
  exact a.ge

theorem charged_test (p : ∀ᵐ y ∂Species.μ, 0 ≤ u y) (w : Species.Momentum → ℝ) :
    (∫ y, w y ∂chargedLaw u) =
      ∫ y, u y * (if y.1 = 5 then 0 else w y) ∂Species.μ := by
  rw [chargedLaw,integral_withDensity_eq_integral_smul (density_meas u)]
  apply integral_congr_ae
  filter_upwards [p] with y h
  rw [NNReal.smul_def,smul_eq_mul]
  simp only [chargedDensity]
  split <;> simp [Real.coe_toNNReal _ h]

theorem charged_charge (p : ∀ᵐ y ∂Species.μ, 0 ≤ u y) (e : ℝ) :
    (∫ y, charges e y.1 ∂chargedLaw u) = ∫ y, u y * charges e y.1 ∂Species.μ := by
  rw [charged_test p]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : y.1 = 5
  · simp [h,charges]
  rw [ite_eq_right h]

theorem momentum_weight (u : Cell) (e : ℝ) :
    Integrable (fun y => u y • Species.weight masses (charges e) y) Species.μ := by
  refine ((L1.integrable_coeFn u).norm.mul_const ‖charges e‖).mono'
    ((Lp.aestronglyMeasurable u).smul
      (Species.weight_cont masses (charges e) masses_pos).aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (Species.weight_norm _ _ masses_pos _) (norm_nonneg _)

theorem charged_current (p : ∀ᵐ y ∂Species.μ, 0 ≤ u y) (e : ℝ) (i : Fin 3) :
    (∫ y, charges e y.1 * velocity y i ∂chargedLaw u) =
      readE (∫ y, u y • Species.weight masses (charges e) y ∂Species.μ) i := by
  let P := PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin 3 => ℝ) i
  rw [charged_test p,← readE.integral_comp_comm (momentum_weight u e),
    ← PiLp.proj_apply (𝕜:=ℝ),← P.integral_comp_comm (readE.integrable_comp (momentum_weight u e))]
  apply integral_congr_ae
  filter_upwards with y
  have j (x : Space) : readE (electric x) = x := by
    ext l
    fin_cases l <;> simp [readE,electric]
  simp only [Species.weight,map_smul,j,smul_eq_mul]
  by_cases h : y.1 = 5
  · simp [h,charges]
  rw [ite_eq_right h]
  rfl

/-- Maxwell's six-component current before extracting its electric part. -/
def flow (e L : ℝ) (g : Fin 6 → ℝ × ℝ → Space → ℝ) (z : ℝ × ℝ) :=
  ∫ y, cellsOf L g z y • Species.weight masses (charges e) y ∂Species.μ

def charge (e L : ℝ) (g : Fin 6 → ℝ × ℝ → Space → ℝ) (z : ℝ × ℝ) :=
  ∫ y, cellsOf L g z y * charges e y.1 ∂Species.μ

theorem plasma_current {g : Fin 6 → ℝ × ℝ → Space → ℝ} (h : ∀ i z p, 0 ≤ g i z p)
    (E B : ℝ × ℝ → Space) (e L : ℝ) (i : Fin 3) :
    (plasma e L g E B).current i = fun z => readE (flow e L g z) i := by
  funext z
  exact charged_current (cell_nonneg (fun a p => h a z p) L) e i

theorem plasma_charge {g : Fin 6 → ℝ × ℝ → Space → ℝ} (h : ∀ i z p, 0 ≤ g i z p)
    (E B : ℝ × ℝ → Space) (e L : ℝ) :
    (plasma e L g E B).charge = charge e L g := by
  funext z
  exact charged_charge (cell_nonneg (fun a p => h a z p) L) e

end Kinetic
end PlasmaLean.Circular.Construction.Flow.Persist.Planar
