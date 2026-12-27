/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutSILimit

/-! # Common bounds on the reference densities and the measured profiles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Cuts

open Metric PhaseMoment Bath.Burn.Retain
open Bath.Burn Bath.Burn.Rel
namespace SI


open Bath.Burn.Rel.Kernel

variable {W A O E bad : Set Space} {a : Preparation} {c N t R : ℝ} {x : Space}
  {z : Zone a c 1} {w : Zone a c 0.9}

namespace System
variable {s : System W} {p : Powers}

/-- One bound for all sizes, on the phase cap and counted powers. -/
structure Uniform (s : System W) (p : Powers) (H : ℝ) : Prop where
  base : 10^20 ≤ H
  count : s.maxCount ≤ H
  nuclear : ∀ t ∈ I, ∀ x, ‖p.release t x‖ ≤ H
  heat : ∀ t ∈ I, ∀ x, ‖p.alpha t x‖ ≤ H

variable {H M : ℝ}

theorem zone_bound (u : Zone a c N) (h : t ∈ I) :
    (∀ i, ‖u.number i t‖ ≤ 1) ∧ ‖Fusion.keV*u.measured t‖ ≤ 1 ∧
    ‖Fusion.keV*u.output.rate t‖ ≤ 1 ∧ ‖Fusion.keV*u.deposited.rate t‖ ≤ 1 := by
  refine ⟨fun i => ?_,?_,?_,?_⟩
  · obtain ⟨l,r⟩ := u.numbers h i
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_trans (by cases i <;> norm_num [Burn.Operating.charge]) l.le,r⟩
  · let e := u.control.readout h
    have y : u.ion t ≤ e.ions := (u.observation h).upper
    unfold PressureStock.ions at y
    have r := e.range.1
    unfold PressureStock.electron at r
    obtain ⟨_,_,d,l⟩ := u.performance.temperatures t h
    have m : u.measured t ≤ 64 := by
      unfold Zone.measured
      linarith only [y,r,e.fast_bound.1,d.2]
    rw [Real.norm_eq_abs,abs_le,Fusion.keV]
    constructor <;> linarith only [m,l]
  · have r := (rates u.fit a.ht u.d).intensity t h
    change ‖Fusion.keV * (17589 * (rates u.fit a.ht u.d).rate t)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_le,Fusion.keV]
    constructor <;> linarith only [r.1,r.2]
  obtain ⟨l,r,m,_⟩ := u.s.transferred h
  change ‖Fusion.keV * (3*u.s.energy t)‖ ≤ 1
  rw [Real.norm_eq_abs,abs_le,Fusion.keV]
  constructor <;> linarith only [l,r,m]

theorem density {f : Space → ℝ} {d g : ℝ} (u : 10^20 ≤ H) (m : Measurable f)
    (b : ∀ x, ‖f x‖ ≤ H) (a : ‖d‖ ≤ 1) (w : ‖g‖ ≤ 1)
    (r : ∀ᵐ x ∂volume.restrict (E \ bad), f x = O.indicator (nominal A d g) x) :
    CellDensity A O E bad d g H f := by
  refine ⟨m,ae_of_all _ b,?_,?_,r⟩
  · rw [norm_mul]
    exact le_trans (mul_le_of_le_one_right (norm_nonneg _) a)
      (by rwa [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 10^20)])
  rw [norm_mul]
  refine le_trans (mul_le_of_le_one_right (norm_nonneg _) w) (le_trans ?_ u)
  norm_num

theorem Locality.profiles (e : s.Locality p z w A O R)
    (b : Cover A O bad R) (u : s.Uniform p H) (ha : a.Sharp)
    (ma : MeasurableSet A) (mo : MeasurableSet O) (sub : E ⊆ W)
    (m : profileLimit H ≤ M) :
    ProfileData (z.reference ha) (w.reference ha) M A O E bad s.meter.profile := by
  refine ⟨b.meas,fun _ h i => profile_bound sub u.count m h i,?_,?_⟩
  · intro t h i
    filter_upwards [ae_restrict_mem (ma.diff b.meas),e.away b h A] with x hx q
    have j := (q.first hx.1).fixed.observed i
    simpa only [one_mul,Zone.reference] using j
  intro t h i
  filter_upwards [ae_restrict_mem ((mo.diff ma).diff b.meas),e.away b h (O \ A)] with x hx q
  exact (q.second hx.1.1 hx.1.2).fixed.observed i

end System

end SI
end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
