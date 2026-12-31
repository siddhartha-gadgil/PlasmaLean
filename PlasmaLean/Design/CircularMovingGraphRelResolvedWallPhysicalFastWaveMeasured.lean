/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveUnits

/-! # Simultaneous SI electric and dynamic magnetic convergence -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


def discrepancy (r : Physical d L hi α K) (t : ℝ) :=
  forced (field v d.width d.length) (fun s => -r.evolution.J s) t - freeState d t

def electricError (r : Physical d L hi α K) (t : ℝ) :=
  r.system.E t - electric d t

def magneticError (r : Physical d L hi α K) (t : ℝ) :=
  r.system.B t - background d - magnetic d t

theorem conversions (r : Physical d L hi α K) (i : t ∈ Icc (0:ℝ) 10) :
    (MemLp (electricError r t) 2 volume ∧ (∫ a, ‖electricError r t a‖^2) ≤
      scale (electricUnit ε) readE * ‖discrepancy r t‖^2) ∧
    (MemLp (magneticError r t) 2 volume ∧ (∫ a, ‖magneticError r t a‖^2) ≤
      scale (magneticUnit ε) readB * ‖discrepancy r t‖^2) := by
  have h : QuasiMeasurePreserving Spatial.back volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero light_pos.ne')
  have y := h.ae (Lp.coeFn_sub (forced (field v d.width d.length)
    (fun s => -r.evolution.J s) t) (freeState d t))
  constructor
  · apply scale_read
    filter_upwards [r.fields t i,y] with x z k
    rw [electricError,Pi.sub_apply,z.1,electric,discrepancy,k,Pi.sub_apply,
      map_sub,smul_sub]
  apply scale_read
  filter_upwards [r.fields t i,y] with x z k
  rw [magneticError,Pi.sub_apply,Pi.sub_apply,z.2,background,magnetic,smul_add,
    add_sub_cancel_right,discrepancy,k,Pi.sub_apply,map_sub,smul_sub]

structure Approx (r : Physical d L hi α K) (t η : ℝ) : Prop where
  state : ‖discrepancy r t‖ ≤ η
  eMem : MemLp (electricError r t) 2 volume
  bMem : MemLp (magneticError r t) 2 volume
  electric_sq : (∫ a, ‖electricError r t a‖^2) ≤ η^2
  magnetic_sq : (∫ a, ‖magneticError r t a‖^2) ≤ η^2

theorem measured (h : Chamber d L hi) (p : 0 < η) :
    ∀ᶠ α : Fin 6 → ℝ in atTop, ∀ {K} (r : Physical d L hi α K),
    ∀ t ∈ Icc (0:ℝ) 10, Approx r t η := by
  let E := scale (electricUnit ε) readE
  let B := scale (magneticUnit ε) readB
  let C := 1 + Real.sqrt E + Real.sqrt B
  have c : 1 ≤ C := (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
    (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have i := zero_lt_one.trans_le c
  filter_upwards [all_time h (div_pos p i)] with α g K r t u
  have l : ‖discrepancy r t‖ ≤ η/C := g r t u
  have a (x : ℝ) (q : 0 ≤ x) (j : Real.sqrt x ≤ C) : x * ‖discrepancy r t‖^2 ≤ η^2 := by
    rw [← Real.sq_sqrt q,← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_right j (norm_nonneg _)).trans ((le_div_iff₀' i).mp l)) 2
  obtain ⟨⟨m,n⟩,⟨y,z⟩⟩ := conversions r u
  refine ⟨l.trans (div_le_self p.le c),m,y,n.trans (a _ (scale_nonneg ..) ?_),
    z.trans (a _ (scale_nonneg ..) ?_)⟩
  · exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (Real.sqrt_nonneg B))
  exact le_add_of_nonneg_left (by positivity)

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
