/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltDecay

/-! # Finite speed expansions and their derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

variable {y : ℕ → ℝ → ℝ → ℝ}

def partialSum (y : ℕ → ℝ → ℝ → ℝ) (j k n : ℕ) (v t z : ℝ) :=
  ∑ i ∈ Finset.range (n+1), v^i * jet y j k i t z

def radialSum (y : ℕ → ℝ → ℝ → ℝ) (j k n : ℕ) (v t z : ℝ) :=
  ∑ i ∈ Finset.range (n+1), ((i:ℝ)*v^(i-1)) * jet y j k i t z

theorem Chain.smooth (c : Chain y) (j k n : ℕ) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ => partialSum y j k n x.1 x.2.1 x.2.2) := by
  unfold partialSum
  apply ContDiff.sum
  intro i _
  exact (contDiff_fst.pow i).mul ((c.regular j k i).smooth.comp contDiff_snd)

theorem Chain.partial_time (c : Chain y) (j k n : ℕ) (v t z : ℝ) :
    HasDerivAt (fun s => partialSum y j k n v s z) (partialSum y (j+1) k n v t z) t := by
  unfold partialSum
  simp_rw [c.jet_time j k]
  exact HasDerivAt.fun_sum fun i _ => ((c.regular j k i).timeDeriv t z).const_mul _

theorem Chain.partial_z (c : Chain y) (j k n : ℕ) (v t z : ℝ) :
    HasDerivAt (partialSum y j k n v t) (partialSum y j (k+1) n v t z) z := by
  unfold partialSum
  simp_rw [jet_space y j k]
  exact HasDerivAt.fun_sum fun i _ => ((c.regular j k i).spaceDeriv t z).const_mul _

theorem partial_v (y : ℕ → ℝ → ℝ → ℝ) (j k n : ℕ) (v t z : ℝ) :
    HasDerivAt (fun a => partialSum y j k n a t z) (radialSum y j k n v t z) v := by
  unfold partialSum radialSum
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pow i v).mul_const _

theorem partial_step (y : ℕ → ℝ → ℝ → ℝ) (j k n : ℕ) (v t z : ℝ) :
    partialSum y j k (n+1) v t z =
      partialSum y j k n v t z + v^(n+1)*jet y j k (n+1) t z :=
  Finset.sum_range_succ _ _

theorem partial_zero (y : ℕ → ℝ → ℝ → ℝ) (j k : ℕ) (v t : ℝ) :
    partialSum y j k 0 v t = jet y j k 0 t := by
  funext z
  simp [partialSum]

theorem Chain.partial_meridian (c : Chain y) (j k n : ℕ) (v t z : ℝ) :
    meridian 0 (partialSum y j k n v t) z =
      (1-z^2) * partialSum y j (k+2) n v t z -
      4*z*partialSum y j (k+1) n v t z - 2*partialSum y j k n v t z := by
  have d : deriv (partialSum y j k n v t) = partialSum y j (k+1) n v t :=
    funext fun z => (c.partial_z j k n v t z).deriv
  unfold meridian
  rw [d,(c.partial_z j (k+1) n v t z).deriv]
  norm_num

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
