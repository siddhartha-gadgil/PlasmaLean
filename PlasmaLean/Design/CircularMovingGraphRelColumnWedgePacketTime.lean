/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketSpherical

/-! # Smooth spacetime primitives vanishing strictly before the pulse endpoint -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Packet
open Remove

/-- A nonnegative time test on the whole line, flat beyond an interior
terminal slice. Only its prescribed derivative is used inside the pulse. -/
structure TimeTest (T : ℝ) (θ ξ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ θ
  compact : HasCompactSupport θ
  nonneg : ∀ t, 0 ≤ θ t
  stop : ∃ t < T, ∀ s, t ≤ s → θ s = 0
  cont : Continuous ξ
  pos : ∀ t, 0 ≤ ξ t
  deriv : ∀ t ∈ Icc 0 T, HasDerivAt θ (-ξ t) t

def tail (T : ℝ) (ξ : ℝ → ℝ) (s : ℝ) := ∫ t in s..T, ξ t

def finish (T : ℝ) (n : ℕ) (s : ℝ) :=
  smoothTransition (((n:ℝ)+1)*(T-s)-1)

def trimmed (T : ℝ) (ψ : ℝ → ℝ) (n : ℕ) (s : ℝ) := finish T n s * ψ s

def primitive (T : ℝ) (ψ : ℝ → ℝ) (n : ℕ) (s : ℝ) :=
  smoothTransition (s+2)*tail T (trimmed T ψ n) s

variable {T : ℝ} {ξ ψ : ℝ → ℝ}

theorem tail_deriv (T : ℝ) (c : Continuous ξ) (s : ℝ) :
    HasDerivAt (tail T ξ) (-ξ s) s :=
  intervalIntegral.integral_hasDerivAt_left (c.intervalIntegrable _ _)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

theorem tail_smooth (T : ℝ) (c : ContDiff ℝ ∞ ξ) : ContDiff ℝ ∞ (tail T ξ) := by
  refine contDiff_infty_iff_deriv.mpr
    ⟨fun s => (tail_deriv T c.continuous s).differentiableAt,?_⟩
  rw [show deriv (tail T ξ) = fun s => -ξ s from
    funext fun s => (tail_deriv T c.continuous s).deriv]
  exact c.neg

theorem trim_smooth (T : ℝ) (c : ContDiff ℝ ∞ ψ) (n : ℕ) :
    ContDiff ℝ ∞ (trimmed T ψ n) :=
  (smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ (fun s : ℝ => ((n:ℝ)+1)*(T-s)-1) by fun_prop)).mul c

theorem trim_stop (T : ℝ) (ψ : ℝ → ℝ) (n : ℕ) :
    ∃ t < T, ∀ s, t ≤ s → tail T (trimmed T ψ n) s = 0 := by
  have p : 0 < (n:ℝ)+1 := by positivity
  have q : T-1/((n:ℝ)+1) < T := sub_lt_self _ (by positivity)
  refine ⟨_,q,fun s u => ?_⟩
  have z (x : ℝ) (v : T - 1/((n:ℝ)+1) ≤ x) : trimmed T ψ n x = 0 := by
    have y : T-x ≤ 1/((n:ℝ)+1) := by linarith
    have k : ((n:ℝ)+1)*(T-x)-1 ≤ 0 := sub_nonpos.mpr
      (by rw [mul_comm]; exact (le_div_iff₀ p).mp y)
    rw [trimmed,finish,smoothTransition.zero_of_nonpos k,zero_mul]
  unfold tail
  have t : Set.EqOn (trimmed T ψ n) (fun _ => 0) (uIcc s T) := by
    intro x y
    exact z x ((le_min u q.le).trans y.1)
  rw [intervalIntegral.integral_congr t]
  simp

theorem primitive_test (T : ℝ) (c : ContDiff ℝ ∞ ψ) (m : ∀ t, 0 ≤ ψ t) (n : ℕ) :
    TimeTest T (primitive T ψ n) (trimmed T ψ n) := by
  have d := trim_smooth T c n
  have h := tail_smooth T d
  obtain ⟨t,v,u⟩ := trim_stop T ψ n
  have j (s : ℝ) : 0 ≤ trimmed T ψ n s := mul_nonneg (smoothTransition.nonneg _) (m s)
  have e (s : ℝ) (b : t ≤ s) : primitive T ψ n s = 0 := by
    rw [primitive,u s b,mul_zero]
  refine ⟨(smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul h,
    ?_,?_,⟨t,v,e⟩,d.continuous,j,?_⟩
  · refine HasCompactSupport.intro (isCompact_Icc (a := (-2:ℝ)) (b := T)) fun s l => ?_
    by_cases a : t ≤ s
    · exact e s a
    have b : s+2 ≤ 0 := by
      have f : ¬(-2:ℝ) ≤ s := fun k => l ⟨k,(lt_of_not_ge a).le.trans v.le⟩
      linarith
    rw [primitive,smoothTransition.zero_of_nonpos b,zero_mul]
  · intro s
    by_cases a : t ≤ s
    · exact (e s a).ge
    exact mul_nonneg (smoothTransition.nonneg _)
      (intervalIntegral.integral_nonneg ((lt_of_not_ge a).le.trans v.le) (fun x _ => j x))
  · intro s l
    have a := tail_deriv T d.continuous s
    apply a.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show -1 < s by linarith [l.1])] with x hx
    rw [primitive,smoothTransition.one_of_one_le (show 1 ≤ x+2 by linarith),one_mul]

theorem primitive_le (c : ContDiff ℝ ∞ ψ) (m : ∀ t, 0 ≤ ψ t) (n : ℕ)
    {s : ℝ} (l : s ∈ Icc 0 T) : primitive T ψ n s ≤ tail T ψ s := by
  rw [primitive,smoothTransition.one_of_one_le (show 1 ≤ s+2 by linarith [l.1]),one_mul]
  exact intervalIntegral.integral_mono_on l.2
    ((trim_smooth T c n).continuous.intervalIntegrable _ _) (c.continuous.intervalIntegrable _ _)
      (fun x _ => mul_le_of_le_one_left (m x) (smoothTransition.le_one _))

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
