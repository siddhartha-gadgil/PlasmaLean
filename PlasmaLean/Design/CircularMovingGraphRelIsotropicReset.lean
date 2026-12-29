/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicAuxiliary

/-! # The electron and thermal helium slots -/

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

theorem electrons (w : Windows s) :
    ∃ F, Packet V 2 F ∧ Invariant F := by
  have n := r.number s.v 2
  have l := r.rate (s.coldRate b P)
  have h := r.rate (s.hotRate b)
  apply r.recover ((l.mul (n.mul (Coeff.profile b.low))).add
    (h.mul (n.mul (Coeff.profile b.high)))) ((l.add h).mul w.outer)
  intro t ht
  filter_upwards [species_ae (r.law t (Ioo_subset_Icc_self ht)) 2] with x j
  rw [j]
  norm_num [Reaction.physical,Transfer.Window.source,place]
  ring

theorem ash : ∃ F, Packet V 3 F ∧ Invariant F := by
  apply r.recover ((r.rate (s.alphaRate b)).mul
    ((r.number s.w 4).mul (Coeff.profile b.ash))) Coeff.zero
  intro t ht
  filter_upwards [species_ae (r.law t (Ioo_subset_Icc_self ht)) 3] with x j
  rw [j]
  norm_num [Reaction.physical,Transfer.Window.source,place]

end Track

end Isotropic
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
