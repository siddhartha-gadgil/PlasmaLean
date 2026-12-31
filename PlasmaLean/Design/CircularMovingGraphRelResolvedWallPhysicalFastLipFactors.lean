/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastLipFuel
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastLipChart

/-! # Physical birth, reset and slowing factors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

namespace Momentum
open Isotropic
variable {ι E F G : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G]

open Rel.Kernel.Local Rel.Transfer Isotropic
open Rel.Kernel.Local.Reaction (Parameters species_ae)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Pulse.Exterior
variable {b : Calibrated} {s : Sensors} {P : Parameters} {Q : ℝ}
    {u : ι → Fin 6 → Space → ℝ} {V : ι → ℝ → Cell}
    (r : ∀ i, Track b s P Q (u i) (V i))
    (seed : ∀ j : Fin 6, FamilyBound (fun i (_ : ℝ) => u i j))

theorem controlled {a : Transfer.Block} (g : Transfer.Rate a 1) (V : ι → ℝ → Cell) :
    FamilyBound (fun i t (_ : Space) => g.val t (V i t)) :=
  FamilyBound.scalar (C:=(g.max:ℝ)) fun i t _ => by
    obtain ⟨u,v⟩ := g.bound t (V i t)
    exact (Real.norm_of_nonneg u).trans_le v

include r in
theorem amounts (w : Transfer.Window) (p : w.M = s.v.M) (j : Fin 6) :
    FamilyBound (fun i (_t : ℝ) (_ : Space) => w.number j (V i _t)) := by
  let B := closedBall (0:Space) w.W
  refine FamilyBound.scalar (C:=s.v.M * volume.real B) ?_
  intro i t ht
  have u := (r i).box t ht
  rw [Window.number,p,u.fix,← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=B)
    (fun x hx => by rw [w.cut x hx,zero_mul])]
  refine norm_setIntegral_le_of_norm_le_const_ae'
    (isCompact_closedBall _ _).measure_lt_top ?_
  filter_upwards [species_ae u j] with x c _
  rw [norm_mul,Real.norm_of_nonneg (w.input x).1,Real.norm_of_nonneg c.1]
  exact (mul_le_of_le_one_left c.1 (w.input x).2).trans c.2

include r seed in
theorem daughters {out : Space × Space → Bath.Direction → Space} (a : ProductChart out) :
    FamilyBound (fun i => birth a b s P (u i) (V i)) :=
  (deuterium r seed).source (tritium r seed) a P
    (fun i t => (r i).d_packet.cts t) (fun i t => (r i).t_packet.cts t)

theorem fixed {f : Space → ℝ} (c : Coeff (fun _ => f)) :
    FamilyBound (fun (_ : ι) (_ : ℝ) => f) :=
  FamilyBound.of_smooth (contDiff_one_iff_fderiv.mpr
    ⟨c.regular.diff 0,c.regular.grad.comp
      ((continuous_const (y:=(0:ℝ))).prodMk continuous_id)⟩)

end Momentum

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
