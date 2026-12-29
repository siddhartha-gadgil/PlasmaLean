/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSetupTraces

/-! # Initial counts and energy measured at full resolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved.Setup
open Mild Rel.Transfer PhotonCost Mollifier
open Rel.Kernel.Local.Reaction (species_ae)
open Mild.Pulse
open Stability

variable {τ β c e M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {θ : Mollifier.Traces v} {J : Gaps θ}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x e M 10}
    {d : BalancedPulse b W S w Λ L F hi rate} {u : ℝ → Space → Cell}

/-- Inventories are divided by the common volume scale, just as in
the gain comparison. No nominal density replaces the launch data. -/
def stock (u : ℝ → Space → Cell) (Λ : ℝ) (i : Fin 6) :=
  (∫ z, rawCount (u 0 z) i) / Λ^3

def six_heat (u : ℝ → Space → Cell) (Λ : ℝ) :=
  (∫ z, totalHeat (u 0 z)) / Λ^3

def preparationLoss (u : ℝ → Space → Cell) (Λ : ℝ) :=
  50*electrons u Λ - six_heat u Λ

theorem count_eq (tr : d.evolution.Traced u) :
    stock u Λ 0 = electrons u Λ / 2 ∧ stock u Λ 1 = electrons u Λ / 2 ∧
    stock u Λ 2 = electrons u Λ ∧ ∀ i : Fin 6, 3 ≤ i → stock u Λ i = 0 := by
  have j (i : Fin 6) (h : ∀ᵐ z, rawCount (u 0 z) i = rawCount (u 0 z) 2 / 2) :
      stock u Λ i = electrons u Λ / 2 := by
    rw [stock,electrons,integral_congr_ae h,integral_div]
    ring
  have h := readings tr
  refine ⟨j 0 (h.mono fun _ hz => hz.deuterons),j 1 (h.mono fun _ hz => hz.tritons),rfl,?_⟩
  intro i hi
  rw [stock,integral_eq_zero_of_ae (h.mono fun _ hz => hz.absent i hi),zero_div]

theorem thermal_eq (tr : d.evolution.Traced u) :
    six_heat u Λ = heat u Λ := by
  rw [six_heat,heat,integral_congr_ae ((readings tr).mono fun _ h => h.stocks)]

theorem cost (tr : d.evolution.Traced u) :
    heat u Λ ≤ 48.84 * electrons u Λ := by
  have j := integral_mono_ae (heat_int tr) ((count_int tr 2).const_mul 48.84)
    ((readings tr).mono fun _ h => h.budget)
  rw [integral_const_mul] at j
  rw [heat,electrons,mul_div_assoc']
  exact div_le_div_of_nonneg_right j (pow_pos d.length 3).le

/-- The unassigned part of the 50 keV charge per launch electron is
accounted for as preparation loss. -/
theorem charged (tr : d.evolution.Traced u) :
    1.16*electrons u Λ ≤ preparationLoss u Λ ∧
    six_heat u Λ + preparationLoss u Λ = 50*electrons u Λ := by
  rw [preparationLoss,thermal_eq tr]
  constructor <;> linarith only [cost tr]

end Matched.Resolved.Setup
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
