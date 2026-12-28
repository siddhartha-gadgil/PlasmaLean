/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSignal

/-! # Exterior localization for both corrected interface columns -/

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


variable (r : Pair x y e M P D Z L par α X Y W V)

theorem Pair.untouched (s : Shared x y M P) (hc : par.c = c) (hq : par.q = 0.01)
    (hz : 22 ≤ Z) (cap : P ≤ L) : Untouched r.first ∧ Untouched r.last := by
  have p : 0 < Z := by linarith
  have inner := round_inventory (inventory_exterior s.inner)
  have outer := round_inventory (inventory_exterior s.outer)
  constructor
  · filter_upwards [r.first.left_plasma hc hq cap s.inner p,
      r.first.right_plasma hc hq cap s.outer,Line.slab_interior 10] with z l u t lo hi
    by_cases k : z.2 < 0
    · rw [abs_of_neg k] at lo hi
      obtain ⟨m,g⟩ := l (by linarith [t.2]) (by linarith)
      exact ⟨m.symm ▸ inner z.1,g⟩
    rw [abs_of_nonneg (not_lt.mp k)] at lo hi
    obtain ⟨m,g⟩ := u lo (by linarith [t.2])
    exact ⟨m.symm ▸ outer z.1,g⟩
  filter_upwards [r.last.left_plasma hc hq cap s.outer p,
    r.last.right_vacuum,Line.slab_interior 10] with z l u t lo hi
  by_cases k : z.2 < 0
  · rw [abs_of_neg k] at lo hi
    obtain ⟨m,g⟩ := l (by linarith [t.2]) (by linarith)
    exact ⟨m.symm ▸ outer z.1,g⟩
  rw [abs_of_nonneg (not_lt.mp k)] at lo hi
  obtain ⟨m,g⟩ := u lo (by linarith [t.2])
  exact ⟨m.symm ▸ round_empty,g⟩

def Pair.current (u v h : ℝ) :=
  u * signal e L (linePhase r.first.b r.first.g) h +
    v * signal e L (linePhase r.last.b r.last.g) h

def Pair.trace (u v h : ℝ) :=
  u * drive a.p par e L (fun i s => α i/s^3) (step X Y) (linePhase r.first.b r.first.g) h +
    v * drive a.p par e L (fun i s => α i/s^3) (step W V) (linePhase r.last.b r.last.g) h

theorem Pair.trace_spec (s : Shared x y M P) (hc : par.c = c) (hq : par.q = 0.01)
    (hz : 22 ≤ Z) (cap : P ≤ L) (u v : ℝ) :
    ContinuousOn (r.trace u v) (Icc 0 10) ∧
    r.current u v =ᵐ[volume.restrict (Ioc 0 10)] r.trace u v := by
  obtain ⟨f,g⟩ := r.untouched s hc hq hz cap
  have p := plasma_launch s.inner cap e
  have q := plasma_launch s.outer cap e
  have w := vacuum_launch e L
  constructor
  · exact (continuousOn_const.mul (current_continuous r.first p q f le_rfl)).add
      (continuousOn_const.mul (current_continuous r.last q w g le_rfl))
  filter_upwards [current_trace r.first p q f le_rfl,
    current_trace r.last q w g le_rfl] with h j k
  rw [Pair.current,Pair.trace,j,k]

theorem Pair.trace_limit (s : Shared x y M P) (hz : 0 < Z) (cap : P ≤ L)
    (pos : ∀ i, 0 ≤ α i) (u v : ℝ) :
    Tendsto (fun h => r.trace u v h / h^2) (𝓝[>] 0)
      (𝓝 (u*(impulse x e true X Y 1 + impulse y e false X Y 1) +
        v*impulse y e true W V 1)) := by
  have law : ∀ i, ∃ b : ℝ, 0 ≤ b ∧ ∀ t : ℝ, 0 < t → α i/t^3 = b/t^3 :=
    fun i => ⟨α i,pos i,fun _ _ => rfl⟩
  have l := drive_limit r.first (plasma_launch s.inner cap e) (plasma_launch s.outer cap e)
    law hz (X:=X) (Y:=Y) (fun _ => rfl)
  have k := drive_limit r.last (plasma_launch s.outer cap e) (vacuum_launch e L)
    law hz (X:=W) (Y:=V) (fun _ => rfl)
  have zero : seedImpulse (vacuumSeed (charges e)) false W V 1 = 0 := by
    simp [seedImpulse,vacuumSeed]
  rw [zero,add_zero] at k
  simp only [Pair.trace,add_div,mul_div_assoc]
  exact (l.const_mul u).add (k.const_mul v)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
