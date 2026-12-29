/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicSink

/-! # Simultaneous spherical symmetry of both fuels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


open scoped ENNReal
namespace Isotropic
open Pulse.Exterior RelBackground Column Pulse.Discrepancy.Exterior


open Rel.Kernel.Local Rel.Kernel.Local.Reaction


variable {b : Calibrated} {s : Sensors} {P : Parameters} {Q : ℝ}
    {u : Fin 6 → Space → ℝ} {V : ℝ → Cell}

namespace Track

variable (r : Track b s P Q u V)
include r

theorem init_gap {Y : ℝ → Space → ℝ} {i : Fin 6} (f : Packet V i Y)
    (e : Action) : gap e Q f.smooth.continuous 0 = 0 := by
  ext x
  change Y 0 (e x.val) - Y 0 x.val = 0
  rw [f.init r, r.invariant i _ _ (e.norm_map x.val),sub_self]

theorem fuel_gap (e : Action) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) :
    (gap e Q r.d_packet.smooth.continuous t,
      gap e Q r.t_packet.smooth.continuous t) = 0 := by
  let c := r.d_packet.smooth.continuous
  let f := r.t_packet.smooth.continuous
  let L := d_regular r.cont b s P
  let K := t_regular r.cont b s P
  let d := sink_cont L c
  let h := sink_cont K f
  let x := fun a => (gap e Q c a,gap e Q f a)
  let y := fun a => (gap e Q d a,gap e Q h a)
  have bc : Continuous x := (gap_cont e Q c).prodMk (gap_cont e Q f)
  have z : x 0 = 0 := Prod.ext (r.init_gap r.d_packet e) (r.init_gap r.t_packet e)
  have w (a : ℝ) (_ : a ∈ Ioo 0 10) : HasDerivAt x (y a) a :=
    (gap_deriv e Q c d (sink_deriv L (u 0)) a).prodMk
      (gap_deriv e Q f h (sink_deriv K (u 1)) a)
  obtain ⟨B,_,b₁⟩ := sink_gap e r r.d_packet r.t_packet (scaledRate_bound P.hc P.q)
    (by positivity) (kernel_rotate P e) L

  obtain ⟨C,_,b₂⟩ := sink_gap e r r.t_packet r.d_packet (scaledRate_bound P.hc P.q).flip
    (by positivity) (fun p q => kernel_rotate P e q p) K
  refine zero_of_control (B:=max B C) bc z w ?_ t ht
  intro a ha
  have j := b₁ a (Ioo_subset_Icc_self ha)
  have k := b₂ a (Ioo_subset_Icc_self ha)
  rw [max_comm] at k
  rw [Prod.norm_def]
  exact max_le (j.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg (x a))))
    (k.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg (x a))))

theorem invariant_of_gap {Y : ℝ → Space → ℝ} {i : Fin 6} (f : Packet V i Y)
    (j : ∀ e : Action, ∀ t ∈ Icc (0:ℝ) 10, gap e Q f.smooth.continuous t = 0) :
    Invariant Y := by
  intro t ht x y g
  by_cases l : x ∈ closedBall (0:Space) Q
  · let e : Action := (ℝ ∙ (x-y))ᗮ.reflection
    have w : e x = y := Submodule.reflection_sub g
    have h := congrArg (fun p : C(OrbitBall Q,ℝ) => p ⟨x,l⟩) (j e t ht)
    change Y t (e x) - Y t x = 0 at h
    rw [w] at h
    exact (sub_eq_zero.mp h).symm
  rw [f.off r t ht x l,f.off r t ht y (by simpa only [mem_closedBall_zero_iff,← g] using l)]

theorem d_radial : Invariant (dPath b s P u V) :=
  r.invariant_of_gap r.d_packet fun e t h => congrArg Prod.fst (r.fuel_gap e t h)

theorem t_radial : Invariant (tPath b s P u V) :=
  r.invariant_of_gap r.t_packet fun e t h => congrArg Prod.snd (r.fuel_gap e t h)

end Track

end Isotropic
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
