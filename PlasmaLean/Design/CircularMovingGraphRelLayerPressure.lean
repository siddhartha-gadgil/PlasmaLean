/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLayerResponse

/-! # The pressure carried by a physical packet in every direction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

namespace Layer

open Flight.Species

variable {μ : Measure Space} {ι : Type} [Fintype ι]
    (F : Packet μ) (d : ℝ) {l : ℝ} (N : ℝ) (a : Space) (c : ι → ℝ) (b : ι → Space)

variable [IsFiniteMeasure μ] (h : Radial μ (fun _ => 1)) (p : 0 < l)
include h p

theorem density_stress {m : ℝ} (q : 0 < m) (x : Space) :
    (∫ u, density F d l N a c b u * (⟪x,u⟫ * ⟪x,Profile.speedVector m u⟫)) =
      d*l^2*(N*R μ m l*‖x‖^2 + R₂ μ m l*tensor c b x) := by
  have v (u : Space) : ⟪x,Profile.speedVector m (l • u)⟫ =
      reciprocal m l u * (l*⟪x,u⟫) := by
    rw [Profile.speedVector,real_inner_smul_right,real_inner_smul_right,
      shellK,add_sub_cancel,reciprocal,Collision.H]
  rw [density_test F d N a c b p (g:=fun u => ⟪x,u⟫ * ⟪x,Profile.speedVector m u⟫)
    (by unfold Profile.speedVector shellK; fun_prop)]
  have e := (reciprocal_radial h q l).stress c b N a x
  rw [R,R₂,← e,mul_assoc d (l^2)]
  apply congrArg (d * ·)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [v,real_inner_smul_right]
  ring

end Layer

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
