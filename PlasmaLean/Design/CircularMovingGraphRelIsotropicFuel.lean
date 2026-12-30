/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicPacket

/-! # The two fuel survival equations on an arbitrary initial cell -/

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

/-- Actual attenuation at one momentum. -/
def attenuation (b : Calibrated) (s : Sensors) (V : ℝ → Cell)
    (k : Space × Space → ℝ) (j : Fin 6) (t : ℝ) (x : Space) :=
  (s.theta b).value t (V t) * hazard volume k (fun y => V t (j,y)) x

def fuel (b : Calibrated) (s : Sensors) (V : ℝ → Cell)
    (k : Space × Space → ℝ) (j : Fin 6) (u : Space → ℝ) :=
  linear (fun _ _ => 0) (attenuation b s V k j) u

def kernel (P : Parameters) := scaledRate P.c P.q

def dPath (b : Calibrated) (s : Sensors) (P : Parameters)
    (u : Fin 6 → Space → ℝ) (V : ℝ → Cell) :=
  fuel b s V (kernel P) 1 (u 0)

def tPath (b : Calibrated) (s : Sensors) (P : Parameters)
    (u : Fin 6 → Space → ℝ) (V : ℝ → Cell) :=
  fuel b s V (kernel P ∘ Prod.swap) 0 (u 1)

theorem attenuation_regular (c : Continuous V) (b : Calibrated) (s : Sensors)
    {k : Space × Space → ℝ} (sk : ContDiff ℝ 1 k) (pk : HasCompactSupport k) (i : Fin 6) :
    Regular (attenuation b s V k i) :=
  (Regular.time ((s.theta b).joint.comp (continuous_id.prodMk c))).mul
    (hazard_regular sk pk c i)

theorem d_regular (c : Continuous V) (b : Calibrated) (s : Sensors) (P : Parameters) :
    Regular (attenuation b s V (kernel P) 1) :=
  attenuation_regular c b s (scaled_smooth P) (scaled_compact P) _

theorem t_regular (c : Continuous V) (b : Calibrated) (s : Sensors) (P : Parameters) :
    Regular (attenuation b s V (kernel P ∘ Prod.swap) 0) :=
  attenuation_regular c b s ((scaled_smooth P).comp (contDiff_snd.prodMk contDiff_fst))
    ((scaled_compact P).comp_homeomorph (Homeomorph.prodComm _ _)) _

namespace Track

variable (r : Track b s P Q u V)
include r

theorem d_packet : Packet V 0 (dPath b s P u V) := by
  apply r.solve_slot Regular.zero (d_regular r.cont b s P)
  intro t ht
  filter_upwards [species_ae (r.law t (Ioo_subset_Icc_self ht)) 0] with x h
  rw [h]
  norm_num [attenuation,kernel,Reaction.physical,Transfer.Window.source,place,removal]
  ring

theorem t_packet : Packet V 1 (tPath b s P u V) := by
  apply r.solve_slot Regular.zero (t_regular r.cont b s P)
  intro t ht
  filter_upwards [species_ae (r.law t (Ioo_subset_Icc_self ht)) 1] with x h
  rw [h]
  norm_num [attenuation,kernel,Reaction.physical,Transfer.Window.source,place,removal]
  ring

end Track

end Isotropic
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
