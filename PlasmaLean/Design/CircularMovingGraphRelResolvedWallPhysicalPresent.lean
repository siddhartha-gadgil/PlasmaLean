/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalExp
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRealized

/-! # Recovering the fully measured vessel evolution on all space -/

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
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ}
    {D U : Set Space} {i : Fin 4} {E P : Measure Book}

variable {d : BalancedPulse b W S w Λ L F hi (fun i t => α i / t ^ 3)}

/-- Retain the exact chosen launch when forgetting the coil-energy identity. -/
def prepared (d : BalancedPulse b W S w Λ L F hi rate) : Loaded b W S w Λ :=
  ⟨d.width, d.length, d.thin, d.stress, d.profile, d.initial⟩

def free_run (d : BalancedPulse b W S w Λ L F hi (fun i t => α i / t ^ 3)) :
    (prepared d).Evolution L hi α :=
  let r := d.evolution
  ⟨r.positive, r.le, r.meas, r.ε, r.k, r.pos, r.thin, r.unit, r.run, r.reach, r.Y,
    r.z, r.g, r.J, r.sample, r.law, r.whole, r.energy, r.raw⟩

/-- The selected solution, all densities at every instant and the
electromagnetic drive remain the same. -/
structure Extension (r : Measurement d) (K : ℝ) where
  data : Physical (prepared d) L hi α K
  same : data.evolution = free_run d
  active : data.cells = r.cells
  global : Global r data.system
  Q : Fin 4 → Measure Book
  laws : ∀ i, ∃ B, WeakSDE (domain b.R Λ) data.system i (Q i) B

def ExtendsAt (b : Family J x (Spatial.chargeUnit ε) M 10) (Λ L K : ℝ)
    (hi : Rel.Collision.A + 7000 ≤ F) :=
  ∀ {α : Fin 6 → ℝ}, (∀ i, 0 ≤ α i) →
    ∀ {w W S} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i / t ^ 3)}
      (r : Measurement d), Nonempty (Extension r K)

theorem extends_all (b : Family J x (Spatial.chargeUnit ε) M 10)
    (ql : b.Q < L) (hi : Rel.Collision.A + 7000 ≤ F) :
    ∃ K ≥ (0:ℝ), ∀ᶠ Λ : ℝ in atTop, ExtendsAt b Λ L K hi := by
  obtain ⟨_,bd⟩ := v.cap
  obtain ⟨_,_,_,_,_,_,_,hq,hc⟩ := b.compatible
  have pq : 1 ≤ b.Q :=
    (show (1:ℝ) ≤ 215000 by norm_num).trans ((le_max_left _ _).trans hc)
  have budget := common_all Pulse.Retarded.Tilt.supplies bd (by norm_num : (0:ℝ) < 10)
    pq hq b.box (Spatial.chargeUnit ε) b.R
  obtain ⟨_,_,cost⟩ := budget
  obtain ⟨_,p,prior⟩ := cost L ql F hi
  obtain ⟨K,hK,k⟩ := prior.observed bd p
  obtain ⟨_,R,_,_,pd,j⟩ := Spatial.profiles v.a.p b.P L b.box
  refine ⟨K,hK,?_⟩
  unfold ExtendsAt
  filter_upwards [k] with Λ g α n w W S d
  intro r
  obtain ⟨_,_,sd⟩ := SheetRun.cube_rates n rfl R
  obtain ⟨f⟩ := j r.traces
  obtain ⟨o,ho⟩ := g n d.evolution univ
  let s := system o f pd sd r.traces
  have z : Global r s := by
    refine ⟨Spatial.thermal o f pd sd r.traces, fun _ => rfl, ?_⟩
    intro t ht
    have m : QuasiMeasurePreserving Spatial.back volume volume :=
      Measure.quasiMeasurePreserving_smul volume (inv_ne_zero light_pos.ne')
    filter_upwards [m.ae (ho t ht)] with a h
    obtain ⟨e,j⟩ := h (mem_univ _)
    dsimp only
    rw [system_E,system_B,e,j,Function.comp_apply,CompleteRun.scale_back]
    exact ⟨rfl,rfl⟩
  let e : Physical (prepared d) L hi α K := by
    refine ⟨free_run d, r.cells, r.traces, s, z.thermal, z.rate_eq, ?_, ?_, z.fields⟩
    · intro t x
      rw [system_E, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (o.bound _ _).1 (abs_nonneg _)
    intro t x
    rw [system_B, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (o.bound _ _).2 (abs_nonneg _)
  choose Q j using fun i => e.law i (n _)
  exact ⟨⟨e, rfl, rfl, z, Q, j⟩⟩

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
