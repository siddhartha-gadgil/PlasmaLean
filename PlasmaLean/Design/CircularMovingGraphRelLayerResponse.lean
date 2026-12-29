/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLayerDensity

/-! # Physical charge, momentum and current of a modulated spherical packet -/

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

theorem density_count :
    (∫ u, density F d l N a c b u) = d * N * μ.real univ := by
  have e := density_test F d N a c b p (g:=fun _ => 1) measurable_const
  have j := h.shape_mean c b N a
  simp only [one_mul,integral_const,smul_eq_mul,mul_one] at j
  simpa only [mul_one,j,mul_assoc] using e

theorem density_charge (q : ℝ) :
    (∫ u, q * density F d l N a c b u) = q * d * N * μ.real univ := by
  rw [integral_const_mul,density_count F d N a c b h p]
  ring

theorem density_momentum (x : Space) :
    (∫ u, density F d l N a c b u * ⟪x,u⟫) = d*l*A μ*⟪a,x⟫ := by
  rw [density_test F d N a c b p (g:=fun u => ⟪x,u⟫) (by fun_prop)]
  have e := h.dipole c b N a x
  simp only [one_mul] at e
  simp_rw [real_inner_smul_right,mul_left_comm _ l,integral_const_mul,e]
  unfold A
  ring

theorem density_current {m : ℝ} (q : 0 < m) (x : Space) :
    (∫ u, density F d l N a c b u * ⟪x,Profile.speedVector m u⟫) =
      d*l*R μ m l*⟪a,x⟫ := by
  have v (u : Space) : ⟪x,Profile.speedVector m (l • u)⟫ =
      reciprocal m l u * (l*⟪x,u⟫) := by
    rw [Profile.speedVector,real_inner_smul_right,real_inner_smul_right,
      shellK,add_sub_cancel,reciprocal,Collision.H]
  rw [density_test F d N a c b p (g:=fun u => ⟪x,Profile.speedVector m u⟫)
    (by unfold Profile.speedVector shellK; fun_prop)]
  have e := (reciprocal_radial h q l).dipole c b N a x
  rw [show d*l*R μ m l*⟪a,x⟫ = d*(l*(radiusMoment μ (reciprocal m l) 2 / 3 * ⟪a,x⟫)) by
      unfold R; ring,← e,← integral_const_mul l]
  apply congrArg (d * ·)
  apply integral_congr_ae
  filter_upwards with u
  rw [v]
  ring

end Layer

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
