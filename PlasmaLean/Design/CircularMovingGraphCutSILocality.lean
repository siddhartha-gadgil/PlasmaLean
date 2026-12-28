/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutSIPhase

/-! # Microscopic locality and exterior vacuum for both pressure cells -/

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

/-- Microscopic agreement at points reached by no interface. Only the
thermal measures and two powers are used in this reduction. -/
structure Interior (s : System W) (p : Powers) (u : Zone a c N) (h : t ∈ I) (x : Space) :
    Prop where
  fixed : s.Fixed u h x
  nuclear : p.release t x = 10^20*N * (Fusion.keV*u.output.rate t)
  alpha : p.alpha t x = 10^20*N * (Fusion.keV*u.deposited.rate t)

structure Exterior (s : System W) (p : Powers) (t : ℝ) (x : Space) : Prop where
  empty : s.Vacant t x
  nuclear : p.release t x = 0
  alpha : p.alpha t x = 0

structure Split (A O : Set Space) (P Q U : Prop) (x : Space) : Prop where
  first : x ∈ A → P
  second : x ∈ O → x ∉ A → Q
  outside : x ∉ O → U

def Piece (s : System W) (p : Powers) (z : Zone a c 1) (w : Zone a c 0.9)
    (A O : Set Space) (h : t ∈ I) (x : Space) :=
  Split A O (s.Interior p z h x) (s.Interior p w h x) (s.Exterior p t x) x

theorem Split.eq {P Q U : Prop} (b : Split A O P Q U x)
    {u v f : ℝ} (p : P → f = 10^20*(1:ℝ)*u)
    (q : Q → f = 10^20*0.9*v) (r : U → f = 0) :
    f = O.indicator (nominal A u v) x := by
  classical
  by_cases h : x ∈ O
  · rw [indicator_of_mem h,nominal]
    by_cases a : x ∈ A
    · rw [piecewise_eq_of_mem _ _ _ a,p (b.first a),mul_one]
    · rw [piecewise_eq_of_notMem _ _ _ a,q (b.second h a)]
      ring
  rw [indicator_of_notMem h]
  exact r (b.outside h)

theorem Piece.quiet {h : t ∈ I} (e : s.Piece p z w A O h x) (i : Fin 4) :
    s.flux i t x = 0 := by
  by_cases a : x ∈ A
  · exact (e.first a).fixed.quiet i
  by_cases b : x ∈ O
  · exact (e.second b a).fixed.quiet i
  exact (e.outside b).empty.quiet i

theorem Piece.number {h : t ∈ I} (e : s.Piece p z w A O h x) (i : PulseSpecies) :
    (s.u (position i)).number t x = O.indicator (nominal A (z.number i t) (w.number i t)) x :=
  Split.eq e (fun a => a.fixed.number _) (fun a => a.fixed.number _)
    (fun a => a.empty.number _)

theorem launch_number (u : Zone a c N) (i : PulseSpecies) :
    u.number i 0 = launchShare i := by
  have h : (0:ℝ) ∈ I := by constructor <;> norm_num
  obtain ⟨f,g⟩ := u.fuels h
  rw [u.s.events h,intervalIntegral.integral_same,sub_zero] at f g
  cases i
  · exact f
  · exact g
  · rfl

def Initial (s : System W) (z : Zone a c 1) (w : Zone a c 0.9) (A O : Set Space) :=
  ∀ᵐ x ∂volume,
    Split A O (s.Fixed z (t := 0) (by constructor <;> norm_num) x)
      (s.Fixed w (t := 0) (by constructor <;> norm_num) x) (s.Vacant 0 x) x

theorem Initial.launch (e : s.Initial z w A O) (E : Set Space) : s.Launch A O E := by
  intro i
  filter_upwards [ae_restrict_of_ae e] with x hx
  exact Split.eq hx (fun k => by rw [k.number,launch_number])
    (fun k => by rw [k.number,launch_number]) (fun k => k.number _)

/-- Finite propagation for the three homogeneous regions. -/
structure Locality (s : System W) (p : Powers) (z : Zone a c 1) (w : Zone a c 0.9)
    (A O : Set Space) (R : ℝ) : Prop where
  /-- The SI test needs the measured inventory at launch. Exact homogeneous
  distributions imply this through `Initial.launch`. -/
  initial : ∀ E, s.Launch A O E
  exterior : ∀ t ∈ I, ∀ᵐ x ∂volume, x ∉ cthickening R O → s.Vacant t x
  clear : ∀ t, ∀ h : t ∈ I, ∀ᵐ x ∂volume,
    x ∉ cthickening R (frontier A) → x ∉ cthickening R (frontier O) →
      s.Piece p z w A O h x

structure Cover (A O bad : Set Space) (R : ℝ) : Prop where
  meas : MeasurableSet bad
  inner : cthickening R (frontier A) ⊆ bad
  outer : cthickening R (frontier O) ⊆ bad

theorem Locality.away (e : s.Locality p z w A O R) (b : Cover A O bad R)
    (h : t ∈ I) (D : Set Space) :
    ∀ᵐ x ∂volume.restrict (D \ bad), s.Piece p z w A O h x := by
  have m : ∀ᵐ x ∂volume.restrict (D \ bad), x ∉ bad :=
    ae_mono (Measure.restrict_mono (sdiff_subset_compl D bad) le_rfl) (ae_restrict_mem b.meas.compl)
  filter_upwards [m,ae_restrict_of_ae (e.clear _ h)] with x n d
  exact d (mt (@b.inner _) n) (mt (@b.outer _) n)

end System

end SI
end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
