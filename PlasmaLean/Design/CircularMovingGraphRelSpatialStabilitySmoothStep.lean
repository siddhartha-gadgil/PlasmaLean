/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityEuler

/-! # Uniform first-order control on compact radial packets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

namespace Invariance


variable {Y : Pulse.Exterior.Profile} {S : Set Species.Momentum}

/-- Time smoothness gives a modulus uniform in momentum, including
all six components. -/
theorem local_step (smooth : ∀ i, ContDiff ℝ 1 (Y i)) (m : IsCompact S)
    {ε : ℝ} (p : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (0:ℝ) 10, ∀ h ∈ Ioc (0:ℝ) δ, ∀ y ∈ S,
      ‖value Y (t+h) y - (value Y t y + h * dt Y t y)‖ ≤ ε*h := by
  have c (i) : Continuous (fun z : ℝ × Space => dt Y z.1 (i,z.2)) :=
    ((smooth i).continuous_fderiv (by simp)).clm_apply continuous_const
  have j := (isCompact_Icc (a:=(0:ℝ)) (b:=11)).prod (m.image continuous_snd)
  choose d w u using fun i =>
    Metric.uniformContinuousOn_iff.mp (j.uniformContinuousOn_of_continuous (c i).continuousOn) ε p
  obtain ⟨D,r⟩ := (eventually_all.mpr (fun i => Ioo_mem_nhdsGT (w i))).exists
  refine ⟨min D 1,lt_min (r 0).1 zero_lt_one,?_⟩
  intro t ht h hh y hy
  let G (s : ℝ) := value Y s y - s * dt Y t y
  let H (s : ℝ) := dt Y s y - dt Y t y
  have a (s : ℝ) : HasDerivAt G (H s) s := by
    have k : HasDerivAt (fun s => (s,y.2)) ((1,0) : ℝ × Space) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const _ _)
    have z := (((smooth y.1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s k)
    simpa only [one_mul,Function.comp_def,G,H,value,dt] using!
      z.sub ((hasDerivAt_id' s).mul_const (dt Y t y))
  have b (s) (hs : s ∈ Icc t (t+h)) : ‖H s‖ ≤ ε := by
    have k : s ∈ Icc (0:ℝ) 11 := ⟨ht.1.trans hs.1,by
      linarith only [hs.2,ht.2,hh.2.trans (min_le_right ..)]⟩
    have q : t ∈ Icc (0:ℝ) 11 := ⟨ht.1,by linarith only [ht.2]⟩
    have x : dist (s,y.2) (t,y.2) < d y.1 := by
      rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Real.dist_eq,abs_of_nonneg
        (sub_nonneg.mpr hs.1)]
      linarith only [hs.2,hh.2.trans (min_le_left ..),(r y.1).2]
    rw [show H s = _ from rfl,← dist_eq_norm]
    exact (u y.1 (s,y.2) ⟨k,mem_image_of_mem _ hy⟩
      (t,y.2) ⟨q,mem_image_of_mem _ hy⟩ x).le
  have k : t ≤ t+h := le_add_of_nonneg_right hh.1.le
  have z := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (a s).hasDerivWithinAt) b (convex_Icc t (t+h)) (left_mem_Icc.mpr k)
      (right_mem_Icc.mpr k)
  rw [add_sub_cancel_left,Real.norm_of_nonneg hh.1.le] at z
  convert z using 2
  unfold G
  ring

end Invariance

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
