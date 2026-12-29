/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinRange

/-! # An open low-field sector and its full causal neighborhood -/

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

/-- Observe sufficiently far inside the protected tube and strictly
below the chosen cap. The entire causal past then fits in the same
frequency band, regardless of the field attained elsewhere. -/
def sector (ρ Λ : ℝ) (G : Space → ℝ) :=
  axisTube (ρ/2/2) Λ ∩ {z | G z < 4975^2}

def sectorPast (ρ Λ : ℝ) (G : Space → ℝ) :=
  axisTube (ρ/2) Λ ∩ {z | G z < 5000^2}

namespace MagneticEnvelope
variable (e : MagneticEnvelope d ε ρ Λ M G)
include e

theorem interior_sub : axisTube (ρ/2) Λ ⊆ axisTube ρ Λ :=
  preimage_mono (thickening_mono (half_le_self e.cone.outer.radius.le) _)

theorem sector_sub : sector ρ Λ G ⊆ axisTube (ρ/2) Λ :=
  inter_subset_left.trans (preimage_mono (thickening_mono (half_le_self e.cone.inner.radius.le) _))

theorem sector_open : IsOpen (sector ρ Λ G) :=
  (e.cone.inner.shrink (half_pos e.cone.inner.radius) (half_lt_self e.cone.inner.radius).le).op.inter
    (isOpen_lt e.continuous continuous_const)

theorem sectorPast_open : IsOpen (sectorPast ρ Λ G) :=
  e.cone.inner.op.inter (isOpen_lt e.continuous continuous_const)

theorem sector_positive
    (low : ‖magneticUnit ε • d.v.field d.H (circle 0)‖ ≤ 4974) :
    0 < volume (sector ρ Λ G) := by
  have j := axis_mem (half_pos e.cone.inner.radius) e.cone.inner.scale
  refine e.sector_open.measure_pos volume ⟨_,j,?_⟩
  have m := axis_mem e.cone.outer.radius e.cone.outer.scale
  change G ((SI.light*Λ) • circle 0) < 4975^2
  rw [e.onTube _ m,Dilation.back,inv_smul_smul₀ (mul_pos light_pos e.cone.outer.scale).ne']
  exact lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _) low 2) (by norm_num)

theorem sector_ray (a : SlowlyVarying ρ Λ G) (large : 20/(ρ/2) ≤ Λ)
    {t u : ℝ} (ht : t ∈ Icc (0:ℝ) 10) (hu : u ∈ Icc (0:ℝ) t)
    {z : Space} (hz : z ∈ sector ρ Λ G) {v : Space} (hv : ‖v‖ ≤ SI.light) :
    z - (t-u) • v ∈ sectorPast ρ Λ G := by
  let y := z - (t-u) • v
  have h : dist y z ≤ SI.light*10 := by
    unfold y
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr hu.2),mul_comm]
    exact mul_le_mul hv ((sub_le_self t hu.1).trans ht.2) (sub_nonneg.mpr hu.2) light_pos.le
  have m := axisTube_near e.cone.inner.radius e.cone.inner.scale large hz.1 h
  refine ⟨m,?_⟩
  have g := a y m z (by rw [dist_comm]; exact h)
  change G y < 5000^2
  linarith only [g,show G z < 4975^2 from hz.2]

theorem sector_pass : sector ρ Λ G ⊆ sectorPast ρ Λ G :=
  fun z h => ⟨e.sector_sub h,lt_trans (b:=(4975:ℝ)^2) h.2 (by norm_num)⟩

end MagneticEnvelope
end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
