/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDistinct
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDevice

/-! # Small field variation along physical rays in a large device -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Conduction

open Bath.Burn.Rel.Einstein Grey

open Axis

variable {τ b ε ρ Λ M : ℝ} {d : Device τ b} {G : Space → ℝ}

/-- A relative field estimate on the full ten-light-second ball
around each interior point. It is imposed on the field square. -/
def SlowlyVarying (ρ Λ : ℝ) (G : Space → ℝ) : Prop :=
  ∀ z ∈ axisTube (ρ/2) Λ, ∀ y, dist y z ≤ SI.light*10 → G z ≤ 1.01 * G y

/-- The permitted dilation depends only on the reference data.
The estimate holds for every extension agreeing with the observed
SI field on the outer tube, irrespective of its values elsewhere. -/
theorem eventually_slow (d : Device τ b) (ε ρ : ℝ) :
    ∀ᶠ Λ : ℝ in atTop, ∀ {M : ℝ} {G : Space → ℝ},
      MagneticEnvelope d ε ρ Λ M G → SlowlyVarying ρ Λ G := by
  obtain ⟨_,F,_,c,_,k⟩ := reference_extension d ε
  have a : UniformContinuousOn F (closure (core d.v.R d.v.z)) :=
    d.v.dom.ci.uniformContinuousOn_of_continuous c.continuousOn
  obtain ⟨δ,pδ,small⟩ := Metric.uniformContinuousOn_iff.mp a 0.04 (by norm_num)
  filter_upwards [eventually_gt_atTop (10/δ)] with Λ large M G e z hz y hy
  have yz := axisTube_near e.cone.outer.radius e.cone.outer.scale e.cone.large hz hy
  have zz := axisTube_near e.cone.outer.radius e.cone.outer.scale e.cone.large hz
    (y:=z) (by rw [dist_self]; have := light_pos; positivity)
  let p := Dilation.back (SI.light*Λ)
  have onTube (x : Space) (hx : x ∈ axisTube ρ Λ) : F (p x) = G x := by
    rw [k _ (e.cone.outer.quiet hx).1,← e.onTube x hx,max_eq_right (e.lower x)]
  have s : dist (p y) (p z) < δ := by
    have h := mul_pos light_pos e.cone.outer.scale
    unfold p Dilation.back
    rw [dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr h).le,inv_mul_lt_iff₀ h]
    rw [mul_assoc]
    exact hy.trans_lt (mul_lt_mul_of_pos_left ((div_lt_iff₀ pδ).mp large) light_pos)
  have t := small (p y) (subset_closure (e.cone.outer.quiet yz).1)
    (p z) (subset_closure (e.cone.outer.quiet zz).1) s
  rw [onTube y yz,onTube z zz,Real.dist_eq] at t
  linarith only [(abs_lt.mp t).1,e.lower y]

theorem SlowlyVarying.ray (a : SlowlyVarying ρ Λ G)
    {z : Space} (hz : z ∈ axisTube (ρ/2) Λ) {t u : ℝ}
    (ht : t ∈ Icc (0:ℝ) 10) (hu : u ∈ Icc (0:ℝ) 10)
    {v : Space} (hv : ‖v‖ ≤ SI.light) :
    G z ≤ 1.01 * G (z - (t-u) • v) := by
  apply a z hz
  rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul hv (abs_le.mpr ⟨by linarith only [hu.2,ht.1],by linarith only [ht.2,hu.1]⟩)
    (abs_nonneg _) light_pos.le

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
