/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicProducts

/-! # Smooth representatives for the product birth rates -/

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

variable {out : Outcome}

def birth (a : ProductChart out) (b : Calibrated) (s : Sensors) (P : Parameters)
    (u : Fin 6 → Space → ℝ) (V : ℝ → Cell) (t : ℝ) :=
  a.source P.c P.q (dPath b s P u V t) (tPath b s P u V t)

namespace Track
variable (r : Track b s P Q u V)
include r

theorem birth_smooth (a : ProductChart out) :
    ContDiff ℝ 1 (Function.uncurry (birth a b s P u V)) :=
  a.smooth_source_family (n:=1) P.c contDiff_const
    r.d_packet.smooth r.t_packet.smooth

theorem birth_eq (a : ProductChart out) (o : Channel out)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) :
    a.source P.c P.q (fun x => V t (0,x)) (fun x => V t (1,x)) =ᵐ[volume]
      birth a b s P u V t := by
  have f := physical_fuels P (r.fuel t ht) le_rfl
  have z := f.birth a o
  have w := Reaction.law_eq out
    ((f.fixed 0 (Or.inl rfl)).trans ((r.d_packet.ae t ht).filter_mono (ae_mono cap_le)))
    ((f.fixed 1 (Or.inr rfl)).trans ((r.t_packet.ae t ht).filter_mono (ae_mono cap_le)))
  rw [Reaction.density,w] at z
  exact z.symm.trans (a.source_eq o P.hc P.hq
    (r.d_packet.population r t ht) (r.t_packet.population r t ht)).symm

theorem birth_radial (a : ProductChart out) (o : Channel out) (h : Covariant out) :
    Invariant (birth a b s P u V) := by
  intro t ht
  have d := r.d_packet.population r t ht
  have f := r.t_packet.population r t ht
  have q := product_invariant P o h (r.d_packet.cts t) (r.t_packet.cts t)
    (r.d_radial t ht) (r.t_radial t ht)
  have c : Continuous (birth a b s P u V t) :=
    (r.birth_smooth a).continuous.comp (continuous_const.prodMk continuous_id)
  have j : HasCompactSupport (birth a b s P u V t) :=
    HasCompactSupport.of_support_subset_isCompact a.outputBox_compact
      (a.marginal_support (pair_support _ _ _ _))
  apply radial_density q c j
  intro g cg kg
  obtain ⟨C,bg⟩ := kg.exists_bound_of_continuous cg
  simpa only [mul_comm,birth,kernel] using a.source_test o P.hc P.hq d f cg.measurable bg

end Track

end Isotropic
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
