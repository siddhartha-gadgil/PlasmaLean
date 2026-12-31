/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastODE

/-! # Pointwise kinetic bounds survive the strong high-rate limit -/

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

def safeSlot (b : Family J x (Spatial.chargeUnit ε) M 10)
    (s : ℝ) (z : Species.Phase) (f : ℝ) :=
  f ∈ Icc 0 (b.P.A+s*b.N) ∧ (z.2.1 ∈ fuels → f ∈ Icc 0 b.P.A)

theorem bounds_limit {Z : ℕ → RelJump.Square} {U : RelJump.Square} {t : ℕ → ℝ}
    (u : Tendsto Z atTop (𝓝 U)) (j : Tendsto t atTop (𝓝 s))
    (m : ∀ n, ∀ᵐ z ∂Species.ν, safeSlot b (t n) z (Z n z)) :
    ∀ᵐ z ∂Species.ν, safeSlot b s z (U z) := by
  obtain ⟨φ,i,k⟩ := (tendstoInMeasure_of_tendsto_Lp u).exists_seq_tendsto_ae
  have l := ((j.comp i.tendsto_atTop).mul_const b.N).const_add b.P.A
  filter_upwards [ae_all_iff.mpr m,k] with z hz v
  exact ⟨⟨ge_of_tendsto' v (fun n => (hz (φ n)).1.1),
    le_of_tendsto_of_tendsto' v l (fun n => (hz (φ n)).1.2)⟩,
    fun a => isClosed_Icc.mem_of_tendsto v (Eventually.of_forall fun n => (hz (φ n)).2 a)⟩

theorem Chamber.one_frame (h : Chamber d L hi) (y : Isotropic d L hi Y)
    (p : s ∈ Ioc (0:ℝ) 10) (e : 0 < η) :
    ∃ U : RelJump.Square, dist U (Y s) ≤ η ∧ ∀ᵐ z ∂Species.ν, safeSlot b s z (U z) := by
  obtain ⟨α,⟨r⟩,w⟩ := (h.populated.and (h.controlled.meshed y p e)).exists
  obtain ⟨n,i⟩ := (w r).exists
  have q := i s (left_mem_Icc.mpr p.2)
  have j := q.mem.add (Lp.memLp (Y s))
  rw [sub_add_cancel] at j
  refine ⟨j.toLp _,dist_of_bound j.coeFn_toLp EventuallyEq.rfl q,?_⟩
  have l := Ioc_subset_Icc_self p
  filter_upwards [j.coeFn_toLp,(r.run n).full.evolution.box s l,(r.run n).full.fuel s l]
    with z t g k
  rw [t]
  exact ⟨g,k⟩

/-- The fuel ceiling and the time-dependent phase-density ceiling
hold through the initial layer, also at the relaxed time-zero trace. -/
theorem Chamber.bounds (h : Chamber d L hi) (y : Isotropic d L hi Y)
    (p : s ∈ Icc (0:ℝ) 10) :
    ∀ᵐ z ∂Species.ν, safeSlot b s z (Y s z) := by
  let g := fun n : ℕ => 1/((n:ℝ)+1)
  have l : Tendsto g atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have q (n : ℕ) : 0 < g n := by unfold g; positivity
  let t := fun n => min (s + g n) 10
  have p' (n) : t n ∈ Ioc (0:ℝ) 10 :=
    ⟨lt_min (add_pos_of_nonneg_of_pos p.1 (q n)) (by norm_num),min_le_right _ _⟩
  have j : Tendsto t atTop (𝓝 s) := by
    have a := (l.const_add s).min (tendsto_const_nhds (x:=(10:ℝ)))
    rwa [add_zero,min_eq_left p.2] at a
  choose Z d a using fun n => h.one_frame y (p' n) (q n)
  have u : Tendsto (fun n => Y (t n)) atTop (𝓝 (Y s)) :=
    (y.continuous s p).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨j,Eventually.of_forall fun n => Ioc_subset_Icc_self (p' n)⟩)
  refine bounds_limit (Z:=Z) ?_ j a
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [Metric.tendsto_nhds.mp u _ (half_pos e),l.eventually (gt_mem_nhds (half_pos e))]
    with n w k
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add ((d n).trans_lt k) w).trans_eq (add_halves ε))

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
