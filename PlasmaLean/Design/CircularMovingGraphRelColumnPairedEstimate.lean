/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedTimeBound

/-! # Only the primed angular energy survives the smoothing errors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Absorption

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {W W' : ℝ → Y × Y → ℝ} {η P₀ L₀ α a b : ℝ} {S : Set Y}
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ}

theorem estimate (test : Test T η P₀ L₀ S W W') (i : Fin 6)
    (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (p : 0 < α) (law : ∀ s, 0 < s → angle i s = α/s^3)
    (pa : 0 < a) (pb : 0 < b) (q : 2*b ≤ η)
    (j : JointInt T (Energy.secondCost r i α a b W)) :
    let B := fieldBound i e M P D T par
    (-launchEntropy l r₀ Z i a b η W) ≤
      smoothedIntegral r Q i α a b η W W' + driftIntegral r i a b η W +
      (197 * total T (Energy.secondCost r i α a b W) +
        3 * base α L₀ B P₀ * total T W + error α L₀ P₀ * spinIntegral r i α a b η W) := by
  intro B
  have v := confined_flow r i
  have c := rectangle_smooth a b
  have k := rectangle_compact pa pb
  have m := confined_phase r i
  have wo := fun t (h : t ∈ Icc 0 T) x (l : x ∉ S ×ˢ S) => (test.off t h x l).1
  have y := test.principal_confined α v (confined_average r i pa pb)
    ((confined_source r src i).smooth c.continuous k)
  have f := y.joint (test.compact.prod test.compact) (by
    intro t h x l
    simp [principal,test.adjoint_off α (speciesFlow r i t) h x l,wo t h x l])
  let C := fun t => spinError (speciesPhase r i t) (rectangle a b) (softRate α b)
  let D := fun t => driftError (speciesPhase r i t) (rectangle a b) (speciesFlow r i t)
  have u := paired_abs_integrable (F:=D) test.compact (.joint_cont test.continuous) wo η
    (m.drift c k v)
  have o := paired_spin_integrable (C:=C) test.compact (.joint_cont test.continuous) wo η
    (fun i₀ => m.spin c k (species_local r i) (softRate_bound α pb)
      (softRate_smooth _ _).continuous i₀)
  obtain ⟨int,split⟩ := integral_upper (C:=C) (D:=D) (W:=W) (W':=W')
    (V:=speciesFlow r i) (U:=averaged r i a b) (α:=α) (η:=η)
    (Q:=fun t => sweep (slice (Q i) t) (rectangle a b))
    f u j test.weight_int o L₀ B P₀
  exact (upper_time r test i src p law pa pb q int).trans_eq split

end Absorption

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
