/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicAuxiliary
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicBirth

/-! # The alpha-particle and neutron slots -/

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

theorem product {out : Outcome} (a : ProductChart out) (o : Channel out) (d : Covariant out) :
    Coeff (birth a b s P u V) :=
  ⟨Regular.of_smooth (r.birth_smooth a), r.birth_radial a o d⟩

theorem fast (w : Windows s) : ∃ F, Packet V 4 F ∧ Invariant F := by
  apply r.recover (r.gate.mul (r.product heliumChart channels.1 alpha_covariant))
    ((r.rate (s.alphaRate b)).mul w.fast)
  intro t ht
  filter_upwards [species_ae (r.law t (Ioo_subset_Icc_self ht)) 4,
    r.birth_eq heliumChart channels.1 (Ioo_subset_Icc_self ht)] with x j h
  rw [j]
  norm_num [Reaction.physical,Transfer.Window.source,place,h]
  ring

theorem neutral : ∃ F, Packet V 5 F ∧ Invariant F := by
  apply r.recover (r.gate.mul (r.product neutronChart channels.2 neutron_covariant))
    Coeff.zero
  intro t ht
  filter_upwards [species_ae (r.law t (Ioo_subset_Icc_self ht)) 5,
    r.birth_eq neutronChart channels.2 (Ioo_subset_Icc_self ht)] with x j h
  rw [j]
  norm_num [Reaction.physical,Transfer.Window.source,place,h]

end Track

end Isotropic
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
