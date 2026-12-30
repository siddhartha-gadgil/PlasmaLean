/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedTailRegular

/-! # Matching data before the physical width and device length are selected -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Edge Flight.Species Kernel
variable {a : Preparation} {c N : ℝ} (z : Zone a c N)
  {Ω : Set Space} {q η w L A B : ℝ}

/-- The mollified volume fraction, scalar pressure, current and stress
correction. These are the inputs to the kinetic preparation. -/
structure Sources where
  mass : Space → ℝ
  pressure : Space → ℝ
  current : Space → Space
  stress : Space → Space →ₗ[ℝ] Space

def Sources.data (g : Sources) : Data :=
  ⟨fun x => cold (g.mass x),g.pressure,g.current,g.stress⟩

structure LayerBounds (A B w L : ℝ) (Ω : Set Space) (g : Sources) : Prop where
  region : Region Ω
  compact : IsCompact (closure Ω)
  mass : ContDiff ℝ ∞ g.mass
  unit : ∀ x, g.mass x ∈ Icc (0:ℝ) 1
  gas : ∀ x, x ∈ Ω ↔ 0 < g.mass x
  tail : ∃ s, TailRegular Ω g.mass s
  smoothPressure : ContDiff ℝ ∞ g.pressure
  smoothCurrent : ContDiff ℝ ∞ g.current
  smoothStress : ∀ v, ContDiff ℝ ∞ (fun x => g.stress x v)
  pressure : ∀ x, g.pressure x ∈ Icc (A * g.mass x) (B * g.mass x)
  current : ∀ x, CurrentBound A B w (g.mass x) ‖g.current x‖
  stress : ∀ x v, |⟪g.stress x v,v⟫| ≤ B * (w/L) * g.pressure x * ‖v‖^2
  symmetric : ∀ x u v, ⟪g.stress x u,v⟫ = ⟪u,g.stress x v⟫

variable {g : Sources}

theorem LayerBounds.nonneg (h : LayerBounds A B w L Ω g) (a : 0 < A) (x : Space) :
    0 ≤ g.pressure x :=
  (mul_nonneg a.le (h.unit x).1).trans (h.pressure x).1

theorem LayerBounds.no_gas (h : LayerBounds A B w L Ω g) (a : 0 < A)
    (p : 0 < w) {x : Space} (m : x ∉ Ω) :
    g.pressure x = 0 ∧ g.current x = 0 ∧ g.stress x = 0 := by
  have t := le_antisymm (le_of_not_gt (fun e => m ((h.gas x).mpr e))) (h.unit x).1
  have r : g.pressure x = 0 := le_antisymm
    (by simpa only [t,mul_zero] using (h.pressure x).2) (h.nonneg a x)
  refine ⟨r,?_,?_⟩
  · rcases h.current x with b|⟨s,i,l,_⟩
    · rw [t,mul_zero] at b
      exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right b p)
    exact False.elim ((lt_of_lt_of_le
      (mul_pos (mul_pos a (pow_pos i.1 6)) (tail_pos s)) l).ne t.symm)
  have e (v : Space) : ⟪g.stress x v,v⟫ = 0 := by
    have k := h.stress x v
    rw [r,mul_zero,zero_mul] at k
    exact abs_nonpos_iff.mp k
  apply LinearMap.ext
  intro v
  have j := e (v + g.stress x v)
  rw [map_add,inner_add_left,inner_add_right,e,inner_add_right,e,
    h.symmetric x (g.stress x v) v] at j
  have y : ⟪g.stress x v,g.stress x v⟫ = 0 := by linarith only [j]
  exact inner_self_eq_zero.mp y

theorem LayerBounds.regular (h : LayerBounds A B w L Ω g) (a : 0 < A) (p : 0 < w) :
    Regular Ω g.data := by
  obtain ⟨s,r⟩ := h.tail
  have m (x : Space) (hx : x ∈ Ω) : g.mass x ∈ Ioc (0:ℝ) 1 :=
    ⟨(h.gas x).mp hx,(h.unit x).2⟩
  obtain ⟨b,c⟩ := cooling h.region.op h.mass m r.relative (r.log m)
  exact ⟨h.region,h.compact,b,c,⟨h.smoothPressure,fun _ e => (h.no_gas a p e).1⟩,
    ⟨h.smoothCurrent,fun _ e => (h.no_gas a p e).2.1⟩,
    fun v => ⟨h.smoothStress v,fun _ e => DFunLike.congr_fun (h.no_gas a p e).2.2 _⟩⟩

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
