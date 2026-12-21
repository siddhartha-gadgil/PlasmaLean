/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCartesianSplit

/-! # Physical conductor domain and current extended by zero -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

open Metric

def cylinder (ρ : ℝ) : Set (DiskPoint × ℝ) := closedBall 0 ρ ×ˢ Ico 0 (2*π)

def parameterSet (ρ : ℝ) := split3 ⁻¹' cylinder ρ

theorem parameter_measurable (ρ : ℝ) : MeasurableSet (parameterSet ρ) :=
  split3_preserving.measurable (measurableSet_closedBall.prod measurableSet_Ico)

namespace Mount

variable (m : Mount) {ρ : ℝ}

def conductor (ρ : ℝ) := m.chart '' parameterSet ρ

theorem conductor_sub (ρ : ℝ) : m.conductor ρ ⊆ m.tube ρ := by
  rintro _ ⟨x,hx,rfl⟩
  exact m.inside (p := (split3 x).1) hx.1 _

theorem chart_inj (h : ρ < m.R) : InjOn m.chart (parameterSet ρ) :=
  fun _ hx _ hy eq => split3_bijective.injective (m.coords_injective h hx hy eq)

def volumeCurrent (ρ I : ℝ) (x : Space) : Space := by
  classical
  let q := split3 (Function.invFunOn m.chart (parameterSet ρ) x)
  exact if x ∈ m.conductor ρ then m.current ρ I q.1 q.2 else 0

theorem current_chart (h : ρ < m.R) (I : ℝ) {x : Space} (hx : x ∈ parameterSet ρ) :
    m.volumeCurrent ρ I (m.chart x) =
      m.current ρ I (split3 x).1 (split3 x).2 := by
  have mem : m.chart x ∈ m.conductor ρ := mem_image_of_mem _ hx
  simp only [volumeCurrent,ite_eq_left mem,(m.chart_inj h).leftInvOn_invFunOn hx]

theorem current_on_path (h : ρ < m.R) (I : ℝ) {p : DiskPoint} (hp : p ∈ closedBall 0 ρ)
    {t : ℝ} (ht : t ∈ Ico 0 (2*π)) :
    m.volumeCurrent ρ I (m.path p t) = m.current ρ I p t := by
  obtain ⟨x,hx⟩ := split3_bijective.surjective (p,t)
  have mem : x ∈ parameterSet ρ := by
    change split3 x ∈ cylinder ρ
    rw [hx]
    exact ⟨hp,ht⟩
  simpa only [chart,hx] using m.current_chart h I mem

theorem current_off (I : ℝ) {x : Space} (hx : x ∉ m.conductor ρ) :
    m.volumeCurrent ρ I x = 0 := by simp [volumeCurrent,hx]

end Mount

end PlasmaLean.Circular.CoilControl
