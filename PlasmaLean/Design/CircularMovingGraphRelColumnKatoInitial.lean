/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoTime

/-! # Fixed-width convex tests for the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

variable {T R : ℝ} {χ H U J : ℝ → Y → ℝ} {K : Set Y} {X : Y → ℝ}

def term (R : ℝ) (χ H U J : ℝ → Y → ℝ) (t : ℝ) (x : Y) :=
  dt χ t x * phi R (U t x-H t x) + χ t x * (n R (U t x-H t x) * (J t x-dt H t x))

structure Probe (T : ℝ) (K : Set Y) (χ : ℝ → Y → ℝ) : Prop where
  smooth : ContDiff ℝ 1 (Function.uncurry χ)
  compact : IsCompact K
  off : ∀ t x, x ∉ K → χ t x = 0
  sign : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ χ t x
  spin : ∀ t, SpinFree (χ t)

theorem Probe.zero (c : Probe T K χ) (t : ℝ) (x : Y) (l : x ∉ K) :
    dt χ t x = 0 ∧ fderiv ℝ (χ t) x = 0 := by
  constructor
  · simp [dt,c.off _ _ l]
  have h : χ t =ᶠ[𝓝 x] fun _ => 0 :=
    Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∉ K from c.compact.isClosed.isOpen_compl.mem_nhds l) fun y hy => c.off t y hy
  simp [h.fderiv_eq]

theorem local_time (c : Probe T K χ) (p : 0 < R) (h : ContDiff ℝ 1 (Function.uncurry H))
    (u : Confined T U) (j : Confined T J) :
    Confined T (term R χ H U J) :=
  let a := u.sub (confined h.continuous)
  ((confined (dt_cont c.smooth)).mul (a.through (phi_one p).continuous)).add
    ((confined c.smooth.continuous).mul ((a.through (n_one p).continuous).mul
      (j.sub (confined (dt_cont h)))))

theorem initial (c : Probe T K χ) (p : 0 < R) (h : ContDiff ℝ 1 (Function.uncurry H))
    (u : Confined T U) (j : Confined T J) (sx : Continuous X)
    (law : ∀ x ∈ K, Trace T (X x) (fun t => U t x) (fun t => J t x)) :
    IntegrableOn (fun t => ∫ x, term R χ H U J t x) (Ioc 0 T) ∧
    -(∫ x, χ 0 x * phi R (X x - H 0 x)) ≤ ∫ t in Ioc 0 T, ∫ x, term R χ H U J t x := by
  have m := (local_time c p h u j).joint c.compact fun t _ x l => by
    simp [term,c.off t x l,(c.zero t x l).1]
  have a : Integrable (fun x => χ 0 x * phi R (X x - H 0 x)) :=
    ((slice_space c.smooth 0).continuous.mul
      ((phi_one p).continuous.comp (sx.sub (slice_space h 0).continuous))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact c.compact fun x hx =>
        by_contra fun l => hx (by simp [c.off _ x l]))
  refine ⟨m.integral_prod_left,?_⟩
  rw [integral_integral_swap m,← integral_neg]
  apply integral_mono a.neg m.integral_prod_right
  intro x
  by_cases l : x ∈ K
  · exact temporal (law x l) p (slice_time c.smooth x)
      (c.sign T ⟨(law x l).time,le_rfl⟩ x) (slice_time h x)
  simp [term,c.off _ x l,(c.zero _ x l).1]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
