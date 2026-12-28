/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapStopSample
public import PlasmaLean.Design.CircularMovingGraphRelRetardedField
public import PlasmaLean.Design.CircularMovingGraphMaxwellCosineLaunch

/-! # Positive lifetime of stopped kinetic pulses on a dilated winding -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


open Pulse.Retarded

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₀ C₁ : ℝ} {h : ∀ i, Measurable (rate i)} {s : Sensors}
    {Λ δ ε : ℝ} {k : MaxwellGroup.Kernel}

theorem StoppedRun.caps {amp : ℝ} (r : StoppedRun v H x y e T p P P₀ R N Q L s Λ k h δ amp)
    (b : LaunchCap.Bounds v H C₀) (pl : Q ≤ L) (unit : k.UnitAt ε) (pd : 0 < δ) :
    Caps r.pulse (stopBudget P T N) C₀ L T := by
  have bd (t : ℝ) (ht : t ∈ Icc 0 r.time) : P.A+t*N ≤ P.A+T*N :=
    add_le_add_right (mul_le_mul_of_nonneg_right (ht.2.trans r.le) r.source.safe.growth) _
  refine ⟨r.le,pl,fun t ht => (bd t ht).trans (le_max_left _ _),?_,r.support,pd,
    b.background unit r.background⟩
  exact fun t ht => (add_le_add_left (mul_le_mul_of_nonneg_left (bd t ht)
    r.source.safe.loss) _).trans (le_max_right _ _)

/-- The same lifetime and field bound work for all sufficiently large
dilations and all smoothing radii. No prior survival assumption is needed. -/
theorem StoppedRun.lifetime (b : LaunchCap.Bounds v H C₀)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pt : 0 < T) (pl : Q < L) (h : ∀ i, Measurable (rate i))
    (sg : Pulse.Sample.Singular L rate) (P : Parameters) (N e : ℝ) :
    ∃ B τ : ℝ, 0 ≤ B ∧ 0 < τ ∧ τ ≤ T ∧ ∀ᶠ Λ : ℝ in atTop,
      ∀ {a : Rel.Kernel.Preparation} {c : ℝ} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
        {P₀ R : ℝ} {s : Sensors} {δ ε amp : ℝ} {k : MaxwellGroup.Kernel},
      k.UnitAt ε → 0 < δ →
      ∀ r : StoppedRun v H x y e T pt.le P P₀ R N Q L s Λ k h δ amp,
        τ ≤ r.time ∧ ∀ t ∈ Icc 0 r.time,
          size k r.pos.le (prefixHistory r.le r.u) C₀ t ≤ B := by
  obtain ⟨F,_,d⟩ := LaunchCap.wall_free wall pt
  obtain ⟨B,pb,z⟩ := field_uniform masses_pos (charges e) h sg (stopBudget P T N) C₀ T
    (P.loss+shift P) F
  refine ⟨B,min T ((L-Q)/(1+‖charges e‖*B)),pb,lt_min pt
    (div_pos (sub_pos.mpr pl) (by positivity)),min_le_left _ _,?_⟩
  filter_upwards [d] with Λ v₀ a c x y P₀ R s δ ε amp k unit pd r
  have f := v₀ r.nominal k ε unit
  have j := z (r.caps b pl.le unit pd) r.prepared.2.2 unit
    (fun t ht => f t (Icc_subset_Icc_right r.le ht))
  exact ⟨stop_lower r.stop j,j⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
