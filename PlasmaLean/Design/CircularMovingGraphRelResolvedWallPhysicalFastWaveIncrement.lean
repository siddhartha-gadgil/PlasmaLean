/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveUniform

/-! # Uniform SI field increments through the launch layer -/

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

def transient (d : Loaded b W S w Λ) (α : Fin 6 → ℝ) (t : ℝ) :=
  t • Relaxation.profile d.profile.data (α 0*t) (α 2*t)

theorem no_induction (d : Loaded b W S w Λ) (p : ∀ i, 0 ≤ α i) (i : 0 ≤ t) :
    ∀ᵐ z, readB (transient d α t z) = 0 := by
  have e : Onset.project (transient d α t) = transient d α t := by
    rw [transient,Relaxation.profile,map_smul,map_add,project_average _ _ (mul_nonneg (p 0) i),
      project_average _ _ (mul_nonneg (p 2) i)]
  have v := Onset.select.coeFn_compLpL (transient d α t)
  rw [show Onset.select.compLpL 2 volume (transient d α t) = _ from e] at v
  filter_upwards [v] with z j
  rw [show transient d α t z = Onset.select (transient d α t z) from j,Onset.select,
    ContinuousLinearMap.comp_apply]
  ext x
  fin_cases x <;> simp [readB,injection]

def leadingE (d : Loaded b W S w Λ) (α : Fin 6 → ℝ) (t : ℝ) (z : Space) :=
  electricUnit ε • readE (transient d α t (Spatial.back z))

def regular (r : Physical d L hi α K) (t : ℝ) :=
  actual r t - field v d.width d.length - transient d α t

theorem incremental (r : Physical d L hi α K) (p : ∀ i, 0 ≤ α i) (i : t ∈ Icc (0:ℝ) 10) :
    (MemLp (r.system.E t - leadingE d α t) 2 volume ∧
      (∫ z, ‖r.system.E t z - leadingE d α t z‖^2) ≤
        scale (electricUnit ε) readE * ‖regular r t‖^2) ∧
    (MemLp (r.system.B t - r.system.B 0) 2 volume ∧
      (∫ z, ‖r.system.B t z - r.system.B 0 z‖^2) ≤
        scale (magneticUnit ε) readB * ‖regular r t‖^2) := by
  have h : QuasiMeasurePreserving Spatial.back volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero light_pos.ne')
  let A := field v d.width d.length
  have y := h.ae (Lp.coeFn_sub (actual r t - A) (transient d α t))
  have b := h.ae (Lp.coeFn_sub (actual r t) A)
  have m := h.ae (field_ae v d.width d.length)
  constructor
  · apply scale_read
    filter_upwards [r.fields t i,y,b,m] with x a j k l
    rw [Pi.sub_apply,a.1,leadingE,regular,j,Pi.sub_apply,k,Pi.sub_apply,map_sub,
      map_sub,show A (Spatial.back x) = _ from l,read_electric,sub_zero,smul_sub]
    rfl
  apply scale_read
  filter_upwards [r.fields t i,y,b,h.ae (no_induction d p i.1),r.fields 0 (by norm_num)]
    with x a j k l w
  have e : actual r 0 = A := by simp [actual,forced,interaction,free_zero,A]
  change r.system.B t x - r.system.B 0 x = _
  rw [a.2,w.2,smul_add,smul_add,add_sub_add_right_eq_sub,regular,j,Pi.sub_apply,
    k,Pi.sub_apply,map_sub,map_sub,l,sub_zero,smul_sub]
  rw [← e]
  rfl

/-- One constant precedes all six rates. In particular the magnetic
increment remains quadratic even when the electric layer is linear in
time. The statement compares full-space integrals in SI coordinates. -/
theorem physical_quadratic (d : Loaded b W S w Λ) (h : b.Q ≤ L)
    (hi : Rel.Collision.A + 7000 ≤ F) :
    ∃ C > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc (0:ℝ) 10,
      MemLp (r.system.E t - leadingE d α t) 2 volume ∧
      MemLp (r.system.B t - r.system.B 0) 2 volume ∧
      (∫ z, ‖r.system.E t z - leadingE d α t z‖^2) +
        (∫ z, ‖r.system.B t z - r.system.B 0 z‖^2) ≤ C*t^4 := by
  obtain ⟨A,q,k⟩ := uniform_quadratic d h hi
  let B := scale (electricUnit ε) readE + scale (magneticUnit ε) readB
  have n : 0 ≤ B := add_nonneg (scale_nonneg ..) (scale_nonneg ..)
  refine ⟨1+B*A^2,by positivity,?_⟩
  intro α a K r t i
  obtain ⟨⟨u,p⟩,⟨v,l⟩⟩ := incremental r a i
  refine ⟨u,v,(add_le_add p l).trans ?_⟩
  rw [← add_mul]
  have y : ‖regular r t‖ ≤ A*t^2 := (k α a r t i).1
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) y 2) n).trans ?_
  nlinarith only [show 0 ≤ t^4 by positivity]

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
