/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatMeter

/-! # Uniform sensitivity of activated heat meters -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Mild Rel.Transfer Mollifier Column
open Mild.Pulse Flight Rel.Kernel.Local.Reaction PhaseData
open scoped Classical
namespace Removal

variable {P : Parameters} {s : Sensors} {L B : ℝ} {f g : Cell → ℝ} {b : Calibrated}

def Controlled (P : Parameters) (s : Sensors) (L : ℝ) (f : Cell → ℝ) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ u v, Operation.Covered P s L u → Operation.Covered P s L v →
    |f u - f v| ≤ K*‖u-v‖

theorem gated {k : ℝ≥0} (pg : LipschitzWith k g) (r : ∀ u, g u ∈ Icc 0 B)
    (q : ∀ u, Operation.Covered P s L u →
      (s.theta b).value 0 u ≠ 0 → g u = f u) :
    Controlled P s L (fun u => rawGate b u * f u) := by
  have p := (r 0).1.trans (r 0).2
  refine ⟨(k:ℝ) + ((s.theta b).L:ℝ)*B,by positivity,?_⟩
  let a := (s.theta b).value 0
  have j (u) (d : Operation.Covered P s L u) : rawGate b u * f u = a u * g u := by
    rw [← d.gate b 0]
    by_cases h : (s.theta b).value 0 u = 0
    · simp only [a,h,zero_mul]
    rw [q u d h]
  intro u v du dv
  dsimp only
  rw [j u du,j v dv,← Real.norm_eq_abs]
  have x : ‖a u‖ ≤ 1 := (Real.norm_of_nonneg ((s.theta b).bound 0 u).1).trans_le
    ((s.theta b).bound 0 u).2
  have y := (Real.norm_of_nonneg (r v).1).trans_le (r v).2
  have m : ‖a u - a v‖ ≤ ((s.theta b).L:ℝ)*‖u-v‖ := ((s.theta b).lip 0).norm_sub_le _ _
  rw [show a u*g u-a v*g v = a u*(g u-g v)+(a u-a v)*g v by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul x (pg.norm_sub_le u v) (norm_nonneg _) zero_le_one)
    (mul_le_mul m y (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

theorem radiation (b : Calibrated) (s : Sensors) (P : Parameters) (L : ℝ) :
    Controlled P s L (Operation.radiation b) := by
  apply gated (b:=b) ((s.v.lossRad_reg b).lip.choose_spec 0) (s.v.lossRad_range b)
  intro u d n
  obtain ⟨c,e,k⟩ := s.v.gate_physical b d.box n
  rw [s.v.lossRad_eq b 0,s.v.radiation_eq b 0 u c.le,
    s.v.mean_eq b d.box e.le (Ioo_subset_Icc_self k),s.raw_mean d.box d.full]
  simp only [Window.ions,s.raw_number d.box d.full,rawRadiation]

theorem removed (b : Calibrated) (s : Sensors) (P : Parameters) (L : ℝ) :
    Controlled P s L (Operation.removed b P) := by
  apply gated (b:=b) ((s.coldPower b P).lip 0) ((s.coldPower b P).bound 0)
  intro u d n
  rw [s.removed_eq b P d.box n,s.raw_removed b P d.box d.fuel d.band d.full]

theorem extracted (b : Calibrated) (s : Sensors) (P : Parameters) (L : ℝ) :
    Controlled P s L (Operation.extracted b P) := by
  obtain ⟨X,p,h⟩ := removed b s P L
  obtain ⟨Y,q,g⟩ := radiation b s P L
  refine ⟨X+Y,add_nonneg p q,?_⟩
  intro u v du dv
  rw [Operation.extracted,Operation.extracted,sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add (h _ _ du dv) (g _ _ du dv))

end Removal

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
