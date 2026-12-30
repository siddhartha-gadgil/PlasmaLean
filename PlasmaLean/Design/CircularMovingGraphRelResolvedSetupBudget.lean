/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSetupFloor
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityAbsorbed

/-! # Positive startup budget from the six-species launch -/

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

/-- A complete startup ledger on the full launch. In particular all
initial reaction products have zero inventory. -/
structure Budget (u : ℝ → Space → Cell) (Λ : ℝ) : Prop where
  count_int : ∀ i, Integrable (fun z => rawCount (u 0 z) i)
  heat_int : Integrable (fun z => cellHeat (u 0 z))
  total_int : Integrable (fun z => totalHeat (u 0 z))
  count_pos : 0 < electrons u Λ
  heat_pos : 0 < heat u Λ
  deuterons : stock u Λ 0 = electrons u Λ / 2
  tritons : stock u Λ 1 = electrons u Λ / 2
  absent : ∀ i : Fin 6, 3 ≤ i → stock u Λ i = 0
  identity : six_heat u Λ = heat u Λ
  energy : six_heat u Λ ≤ 48.84 * electrons u Λ
  loss : 1.16 * electrons u Λ ≤ preparationLoss u Λ
  absorbed : six_heat u Λ + preparationLoss u Λ = 50 * electrons u Λ

theorem budget (tr : d.evolution.Traced u) : Budget u Λ := by
  obtain ⟨d₀,t,_,a⟩ := count_eq tr
  obtain ⟨l,j⟩ := charged tr
  have h := (mul_pos (by norm_num : (0:ℝ) < 21.6) (region_pos d)).trans_le
    (integrated_floor tr)
  have e := thermal_eq tr
  have p := h.trans_eq e
  have c := cost tr
  exact ⟨count_int tr,heat_int tr,total_int tr,by linarith only [p,c],p,d₀,t,a,e,e.le.trans c,l,j⟩

theorem Budget.fuel (a : Budget u Λ) :
    stock u Λ 0 + stock u Λ 1 = electrons u Λ := by
  rw [a.deuterons,a.tritons,add_halves]

theorem Budget.loss_pos (a : Budget u Λ) : 0 < preparationLoss u Λ :=
  (mul_pos (by norm_num) a.count_pos).trans_le a.loss

theorem Budget.strict (a : Budget u Λ) : heat u Λ < 50 * electrons u Λ := by
  linarith only [a.absorbed,a.identity,a.loss_pos]

/-- A separate yield estimate suffices for both denominators in the
standard gain readout. No yield estimate is used in proving the budget. -/
theorem Budget.gain (a : Budget u Λ) {Y : ℝ}
    (g : 16.398 * (50 * electrons u Λ) < 17589 * Y) : Absorbed Λ u Y :=
  ⟨a.count_int 2,a.heat_int,a.count_pos,a.heat_pos,a.strict,
    (lt_div_iff₀ (mul_pos (by norm_num) a.count_pos)).mpr g,
    (lt_div_iff₀ a.heat_pos).mpr ((mul_lt_mul_of_pos_left a.strict (by norm_num)).trans g)⟩

/-- Allow any nonnegative actual preparation cost up to the allowance.
The gain bound charging the full allowance remains valid. -/
theorem Budget.allowance (a : Budget u Λ) {Y η loss : ℝ}
    (hn : 0 ≤ loss) (hl : loss ≤ preparationLoss u Λ)
    (hp : 0 ≤ η) (g : η * (50 * electrons u Λ) < 17589 * Y) :
    η < 17589 * Y / (six_heat u Λ + loss) := by
  rw [lt_div_iff₀ (add_pos_of_pos_of_nonneg (a.identity.symm ▸ a.heat_pos) hn)]
  apply lt_of_le_of_lt _ g
  rw [← a.absorbed]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hl) hp

end Matched.Resolved.Setup
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
