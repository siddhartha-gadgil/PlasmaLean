/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveElectric

/-! # A common all-time error scale for both measured fields -/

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


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

def predicted (d : Loaded b W S w Λ) (α : Fin 6 → ℝ) (t : ℝ) (x : Space) :=
  electricUnit ε • readE (composite d α t (Spatial.back x))

def remainder (r : Physical d L hi α K) (t : ℝ) :=
  r.system.E t - predicted d α t

theorem reading (r : Physical d L hi α K) (p : ∀ i, 0 ≤ α i) (i : t ∈ Icc (0:ℝ) 10) :
    let A := actual r t - composite d α t
    (MemLp (remainder r t) 2 volume ∧ (∫ z, ‖remainder r t z‖^2) ≤
      scale (electricUnit ε) readE * ‖A‖^2) ∧
    (MemLp (magneticError r t) 2 volume ∧ (∫ z, ‖magneticError r t z‖^2) ≤
      scale (magneticUnit ε) readB * ‖A‖^2) := by
  have h : QuasiMeasurePreserving Spatial.back volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero light_pos.ne')
  have y := h.ae (Lp.coeFn_sub (actual r t) (composite d α t))
  intro A
  constructor
  · apply scale_read
    filter_upwards [r.fields t i,y] with x z k
    rw [remainder,Pi.sub_apply,z.1,predicted,show A = actual r t - composite d α t from rfl,k,Pi.sub_apply,
      map_sub,smul_sub]
    rfl
  apply scale_read
  filter_upwards [r.fields t i,y,h.ae (magnetic_free d p i.1)] with x z k w
  rw [magneticError,Pi.sub_apply,Pi.sub_apply,z.2,background,magnetic,smul_add,
    add_sub_cancel_right,show A = actual r t - composite d α t from rfl,k,Pi.sub_apply,map_sub,w,smul_sub]
  rfl

structure Estimate (r : Physical d L hi α K) (t η : ℝ) : Prop where
  state : ‖actual r t - composite d α t‖ ≤ η * scaleTime α t
  eMem : MemLp (remainder r t) 2 volume
  bMem : MemLp (magneticError r t) 2 volume
  electric_sq : (∫ z, ‖remainder r t z‖^2) ≤ (η * scaleTime α t)^2
  magnetic_sq : (∫ z, ‖magneticError r t z‖^2) ≤ (η * scaleTime α t)^2

/-- One error divided by t·min(1,(α₀+α₂)t) tends uniformly to zero.
The predicted electric field includes the transient response, whereas
the magnetic field already agrees to this order with the free wave
plus the prescribed winding field. -/
theorem measured (h : Chamber d L hi) (p : 0 < η) :
    ∀ᶠ α : Fin 6 → ℝ in atTop, ∀ {K} (r : Physical d L hi α K),
      ∀ t ∈ Icc (0:ℝ) 10, Estimate r t η := by
  let E := scale (electricUnit ε) readE
  let B := scale (magneticUnit ε) readB
  let C := 1 + Real.sqrt E + Real.sqrt B
  have c : 1 ≤ C := (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
    (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have i := zero_lt_one.trans_le c
  filter_upwards [matched h (div_pos p i),eventually_ge_atTop (0 : Fin 6 → ℝ)]
    with α g m K r t u
  let Y := actual r t - composite d α t
  have z : C * ‖Y‖ ≤ η * scaleTime α t := by
    rw [← le_div_iff₀' i,mul_div_right_comm]
    exact g r t u
  have l : ‖Y‖ ≤ η * scaleTime α t :=
    (le_mul_of_one_le_left (norm_nonneg _) c).trans z
  have a (x : ℝ) (q : 0 ≤ x) (j : Real.sqrt x ≤ C) :
      x * ‖Y‖^2 ≤ (η * scaleTime α t)^2 := by
    rw [← Real.sq_sqrt q,← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_right j (norm_nonneg _)).trans z) 2
  obtain ⟨⟨s,k⟩,⟨y,w⟩⟩ := reading r m u
  refine ⟨l,s,y,k.trans (a _ (scale_nonneg ..) ?_),w.trans (a _ (scale_nonneg ..) ?_)⟩
  · exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (Real.sqrt_nonneg B))
  exact le_add_of_nonneg_left (by positivity)

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
