/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWaveZoneForce

/-! # Comparing a mild kinetic evolution with the forced Maxwell field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
open Fields MeasureTheory Set Filter Topology

open Metric Real MaxwellGroup


variable {P : Type} [MeasurableSpace P] {μ ν : Measure P}
  [SFinite μ] [IsFiniteMeasure ν] {k : MaxwellGroup.Kernel} {h B K : ℝ} {a : Space}
  {V : P → Fiber} {T R A e ρ : ℝ} {u : State} {g : ℝ → State}
  {ι : Type} [Fintype ι] {w : ι → ℝ}
  {Q : ι → PhaseL2 μ →ₗᵢ[ℝ] PhaseL2 μ} {U : ℝ → ℝ → PhaseL2 μ →ₗᵢ[ℝ] PhaseL2 μ}
  {f S : ℝ → PhaseL2 μ} {J : ℝ → Current}


/-- The constants in this estimate need no dependence on the jump rate
or the derivatives of the mollifier. Only the *remaining* source is
required to satisfy the local response bound. -/
theorem response
    (p : ∀ i, 0 ≤ w i) (n : ∑ i, w i = 1) (q : ∀ i, Travels (Q i) 0)
    (tr : ∀ s t, s ≤ t → Travels (U s t) (t-s))
    (b : Mild T ρ U f (fun t => scatter w Q (f t)) S)
    (init : Stationary u a R) (z : LocallyIntegrable g volume)
    (l : ν ≤ μ) (m : Mollifier k h) (j : √(B^2 * ν.real univ) ≤ K)
    (d : ∀ t ∈ Icc 0 T, CurrentLaw ν V (f t) (J t) B ∧ g t = -k.source (J t))
    (v : h ∈ Icc 0 1) (i : 0 < K) (c : 0 ≤ T)
    (x : ∀ t ∈ Icc 0 T, ‖restrictBall a (R+1) (f t)‖ ≤ A)
    (y : ‖restrictBall a R (f 0)‖ ≤ e)
    (o : ∀ r ≤ R, ∀ t ∈ Icc 0 T, ‖restrictBall a (r-t) (S t)‖ ≤
      K*(‖restrictBall a (r-t) (f t)‖ + √(∫ y in ball a (r-t),
        ‖k.observe (forced u g t-u) y‖^2))) :
    Coupled (distance (restrictBall a) f) u g a T R h K A e := by
  have C := causal tr a
  refine ⟨init,z,v,i,c,(norm_nonneg _).trans (x 0 ⟨le_rfl,c⟩),
    (norm_nonneg _).trans y,?_,fun r _ _ _ =>
      (C.time b.continuous r).intervalIntegrable ..,?_,?_⟩
  · intro r hr t ht
    exact ⟨norm_nonneg _,(bigger a ((sub_le_self r ht.1).trans hr) _).trans (x t ht)⟩
  · intro r _
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [(d t ht).2,distance,show r+h-t=r-t+h by ring]
    exact CurrentLaw.full (f t) (d t ht).1 l m j a (r-t)
  intro r hr t ht
  have w : r ≤ R := (le_add_of_nonneg_right v.1).trans hr
  refine (b.control (r := r) (cut := restrictBall a) (fun s _ => scatter_contract p n q (f s) a (r-s)) C ht).trans
    (add_le_add ((bigger a w _).trans y) ?_)
  rw [← intervalIntegral.integral_const_mul]
  have H := ((C.time b.continuous (r+h)).add (gap_cont z u a (r+h))).intervalIntegrable
    (μ := volume) 0 t
  refine intervalIntegral.integral_mono_on ht.1
    ((C.time b.source r).intervalIntegrable ..) (H.const_mul K) ?_
  intro s hs
  change distance (restrictBall a) S r s ≤ K * (distance (restrictBall a) f (r+h) s + gap u g a (r+h) s)
  rw [distance,distance,gap,show r+h-s=r-s+h by ring]
  exact source_bound (a := a) (s := S s) (u := f s) (U := forced u g s-u) (r := r-s) m v.1 i.le (o r w s (Icc_subset_Icc_right ht.2 hs))

end PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
