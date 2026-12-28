/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticField

/-! # The backward radiation cone inside the protected magnetic tube -/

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
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic

open Metric Axis

variable {τ b c ε h η U Λ r A : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C tol : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}


/-- A concentric tube of smaller positive radius retains all pointwise
and measure properties. -/
theorem MagneticTube.shrink (tube : MagneticTube d r Λ) {a : ℝ}
    (pa : 0 < a) (le : a ≤ r) : MagneticTube d a Λ := by
  have sub : axisTube a Λ ⊆ axisTube r Λ := preimage_mono (thickening_mono le _)
  have o : IsOpen (axisTube a Λ) :=
    isOpen_thickening.preimage (show Continuous (Dilation.back (SI.light*Λ)) by
      unfold Dilation.back; fun_prop)
  exact ⟨pa,tube.scale,o,o.measure_pos volume ⟨_,axis_mem pa tube.scale⟩,
    sub.trans tube.quiet,fun z hz => tube.lower z (sub hz)⟩

/-- Every point within ten light-seconds of the half-radius tube
lies in the original tube once the physical dilation is large enough. -/
theorem axisTube_near (pr : 0 < r) (pl : 0 < Λ) (large : 20/r ≤ Λ)
    {z y : Space} (hz : z ∈ axisTube (r/2) Λ) (hy : dist y z ≤ SI.light * 10) :
    y ∈ axisTube r Λ := by
  have p := mul_pos light_pos pl
  have near : dist (Dilation.back (SI.light*Λ) y) (Dilation.back (SI.light*Λ) z) ≤ r/2 := by
    unfold Dilation.back
    rw [dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr p).le,inv_mul_le_iff₀ p]
    have q := (div_le_iff₀ pr).mp large
    exact hy.trans (by linarith only [mul_le_mul_of_nonneg_left q light_pos.le])
  obtain ⟨w,hw,distw⟩ := mem_thickening_iff.mp
    (show Dilation.back (SI.light*Λ) z ∈ thickening (r/2) mirrorAxis from hz)
  refine mem_thickening_iff.mpr ⟨w,hw,?_⟩
  exact (dist_triangle _ (Dilation.back (SI.light*Λ) z) _).trans_lt
    ((add_lt_add_of_le_of_lt near distw).trans_eq (add_halves r))

/-- The original and half-radius magnetic tubes, with space for a
full ten-second radiation cone. -/
structure MagneticCone (d : Device τ b) (r Λ : ℝ) : Prop where
  outer : MagneticTube d r Λ
  inner : MagneticTube d (r/2) Λ
  large : 20/r ≤ Λ

theorem MagneticCone.nonempty (cone : MagneticCone d r Λ) :
    (axisTube (r/2) Λ).Nonempty := ⟨_,axis_mem cone.inner.radius cone.inner.scale⟩

/-- Every backward ray from the smaller tube with speed at most the
speed of light stays in the larger tube back to launch. -/
theorem MagneticCone.ray (cone : MagneticCone d r Λ)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) (u : ℝ) (hu : u ∈ Icc (0:ℝ) t)
    (z : Space) (hz : z ∈ axisTube (r/2) Λ) (v : Space) (hv : ‖v‖ ≤ SI.light) :
    z - (t-u) • v ∈ axisTube r Λ := by
  apply axisTube_near cone.outer.radius cone.outer.scale cone.large hz
  rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr hu.2),mul_comm]
  exact mul_le_mul hv ((sub_le_self t hu.1).trans ht.2) (sub_nonneg.mpr hu.2) light_pos.le

/-- The original radius is retained, without repeating the geometric
selection or the winding construction. -/
theorem magnetic_cone (tubes : ∀ᶠ Λ : ℝ in atTop, MagneticTube d r Λ) :
    ∀ᶠ Λ : ℝ in atTop, MagneticCone d r Λ := by
  filter_upwards [tubes,eventually_ge_atTop (20/r)] with Λ tube large
  exact ⟨tube,tube.shrink (half_pos tube.radius) (half_lt_self tube.radius).le,large⟩

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
