/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarLeading

/-! # Electromagnetic force selected by both actual interface data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

variable {a : Preparation} {c : ℝ} {x : Zone a c 1} {y : Zone a c 0.9}
    {α : Fin 6 → ℝ} {X Y W V : Space}

def step (X Y : Space) (z : ℝ) := if z < 0 then X else Y

theorem incident (u : X 2 = 0) (v : Y 2 = 0) (p : ‖X‖ ≤ D) (q : ‖Y‖ ≤ D) :
    Column.Incident D (step X Y) := by
  refine ⟨Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const,?_,?_,X,Y,fun _ => rfl⟩
  · intro z
    unfold step
    split <;> assumption
  intro z
  unfold step
  split <;> assumption

/-- The two self-consistent planar solutions share physical parameters,
a momentum cap, the shell inventory and the ten-second time interval. -/
structure Pair (x : Zone a c 1) (y : Zone a c 0.9)
    (e M P D Z L : ℝ) (par : Parameters) (α : Fin 6 → ℝ) (X Y W V : Space) where
  first : Realization 10 e M P D Z L a.p par (fun i s => α i/s^3) (step X Y)
    (plasmaSeed x e) (plasmaSeed y e)
  last : Realization 10 e M P D Z L a.p par (fun i s => α i/s^3) (step W V)
    (plasmaSeed y e) (vacuumSeed (charges e))

theorem pair_exists (s : Shared x y M P) (hc : par.c = c) (hq : par.q = 0.01)
    (ha : M ≤ par.A) (hz : 0 < Z) (large : referenceCap e M P D 10 par ≤ L)
    (pos : ∀ i, 0 ≤ α i) (m : Column.Incident D (step X Y))
    (n : Column.Incident D (step W V)) :
    Nonempty (Pair x y e M P D Z L par α X Y W V) := by
  obtain ⟨⟨r,_,_⟩,⟨t,_,_⟩⟩ := s.interfaces hc hq ha hz large pos m n
  exact ⟨⟨r,t⟩⟩

def Pair.scaled (r : Pair x y e M P D Z L par α X Y W V) (u v h : ℝ) :=
  u * (forceTotal e L h (step X Y) (linePhase r.first.b r.first.g) / h^2) +
    v * (forceTotal e L h (step W V) (linePhase r.last.b r.last.g) / h^2)

theorem Pair.limit (r : Pair x y e M P D Z L par α X Y W V)
    (s : Shared x y M P) (hz : 0 < Z) (large : referenceCap e M P D 10 par ≤ L)
    (pos : ∀ i, 0 ≤ α i) (u v : ℝ) :
    Tendsto (r.scaled u v) (𝓝[>] 0)
      (𝓝 (u*(impulse x e true X Y 1 + impulse y e false X Y 1) +
        v*impulse y e true W V 1)) := by
  have cap := (referenceCap_lt _ _ _ _ _ _).le.trans large
  have law : ∀ i, ∃ b : ℝ, 0 ≤ b ∧ ∀ t : ℝ, 0 < t → α i/t^3 = b/t^3 :=
    fun i => ⟨α i,pos i,fun _ _ => rfl⟩
  have l := force_limit r.first (plasma_launch s.inner cap e) (plasma_launch s.outer cap e)
    law hz (X:=X) (Y:=Y) (fun _ => rfl)
  have k := force_limit r.last (plasma_launch s.outer cap e) (vacuum_launch e L)
    law hz (X:=W) (Y:=V) (fun _ => rfl)
  have zero : seedImpulse (vacuumSeed (charges e)) false W V 1 = 0 := by
    simp [seedImpulse,vacuumSeed]
  rw [zero,add_zero] at k
  exact (l.const_mul u).add (k.const_mul v)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
