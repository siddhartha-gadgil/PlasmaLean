/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchEnvelopeBounds

/-! # Uniform first-variation comparison for maxima with changing labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

namespace Envelope

variable {E Z : Type} [TopologicalSpace E] [TopologicalSpace Z]
    {D : Set E} {S : Set Z}
    {F G H : ℝ → Z → E → ℝ} {t s : ℝ} {x : E} {z : Z} {A B : Z → ℝ}



def slopeValue (D : Set E) (F : ℝ → Z → E → ℝ) (t : ℝ) (z : Z) :=
  (topValue D F t z - topValue D F 0 z)/t

def limitValue (D : Set E) (F H : ℝ → Z → E → ℝ) (t ε : ℝ) (z : Z) :=
  slopeValue D F t z - t/2 * (floorValue D F H z - ε)

variable (a : Family D F G H) (k : IsCompact S)
include a

theorem Family.slope (t : ℝ) : Continuous (slopeValue D F t) :=
  ((a.top t).sub (a.top 0)).div_const _

theorem Family.limit (t ε : ℝ) : Continuous (limitValue D F H t ε) :=
  (a.slope t).sub (continuous_const.mul (a.floor.sub continuous_const))

include k

theorem Family.lower {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z ∈ S, ∀ x ∈ D,
      F 0 z x = topValue D F 0 z → G 0 z x < limitValue D F H t ε z := by
  let P := fun q : ℝ × Z × E =>
    F 0 q.2.1 q.2.2 < topValue D F 0 q.2.1 ∨
      floorValue D F H q.2.1 - ε < H q.1 q.2.1 q.2.2
  have o : IsOpen {q | P q} :=
    (isOpen_lt ((a.slice 0).comp continuous_snd) ((a.top 0).comp continuous_snd.fst)).union
      (isOpen_lt ((a.floor.comp continuous_snd.fst).sub continuous_const) a.h)
  have b := uniform (P:=P) a.cp k o (by
    intro z _ x hx
    rcases (a.le 0 z hx).lt_or_eq with i|i
    · exact Or.inl i
    right
    obtain ⟨_,_,_,j⟩ := a.low z
    have y := j x hx
    rw [i,sub_self,add_zero] at y
    exact (sub_lt_self _ p).trans_le y)
  filter_upwards [positive_range b] with t ht z hz x hx j
  have w := above (b:=floorValue D F H z - ε) ht.1 (fun s => a.d s z x)
    (fun s => a.e s z x) (fun s hs =>
      (ht.2 s (Ioo_subset_Icc_self hs) z hz x hx).resolve_left (not_lt_of_ge j.ge))
  rw [j] at w
  rw [limitValue,slopeValue,lt_sub_iff_add_lt,lt_div_iff₀ ht.1]
  linarith only [w,a.le t z hx]

theorem Family.upper (c : Continuous B)
    (h : ∀ z ∈ S, ∀ x ∈ D, F 0 z x = topValue D F 0 z → G 0 z x < B z) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z ∈ S, slopeValue D F t z ≤ B z := by
  let P := fun q : (ℝ × ℝ) × Z × E =>
    F q.1.1 q.2.1 q.2.2 < topValue D F 0 q.2.1 + q.1.1 * B q.2.1 ∨
      G q.1.2 q.2.1 q.2.2 < B q.2.1
  have o : IsOpen {q | P q} :=
    (isOpen_lt (a.f.comp (continuous_fst.fst.prodMk continuous_snd))
      (((a.top 0).comp continuous_snd.fst).add
        (continuous_fst.fst.mul (c.comp continuous_snd.fst)))).union
      (isOpen_lt (a.g.comp (continuous_fst.snd.prodMk continuous_snd))
        (c.comp continuous_snd.fst))
  have b := uniform (P:=P) a.cp k o (by
    intro z hz x hx
    rcases (a.le 0 z hx).lt_or_eq with i|i
    · left
      simpa using i
    exact Or.inr (h z hz x hx i))
  obtain ⟨δ,d,m⟩ := Metric.eventually_nhds_iff.mp b
  filter_upwards [Ioo_mem_nhdsGT d] with t ht z hz
  obtain ⟨x,hx,e⟩ := a.high t z
  rw [slopeValue,← e,div_le_iff₀ ht.1,mul_comm]
  by_contra! y
  apply not_lt_of_ge y.le
  refine (sub_le_sub_left (a.le 0 z hx) (F t z x)).trans_lt ?_
  apply below ht.1 (fun s => a.d s z x)
  intro s hs
  have i : dist (t,s) (0 : ℝ × ℝ) < δ := by
    rw [dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos ht.1,abs_of_pos hs.1]
    exact max_lt ht.2 (hs.2.trans ht.2)
  exact (m i z hz x hx).resolve_left (not_lt_of_ge (show topValue D F 0 z + t * B z ≤ F t z x by
    linarith only [y]))

theorem Family.growth {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∀ z ∈ S, slopeValue D F s z ≤ limitValue D F H t ε z := by
  filter_upwards [a.lower k p] with t ht
  exact a.upper k (a.limit t ε) ht

end Envelope

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
