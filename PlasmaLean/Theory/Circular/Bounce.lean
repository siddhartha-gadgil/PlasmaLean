/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Error propagation and conditional trapping between iterate returns

The comparison map G may be the time-step map of the longitudinal action
flow and F the actual full bounce return on a mirror section. Only the
order-zero norm is estimated. This does not produce an invariant curve.
Maps can be extended arbitrarily away from their working sets.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Bounce

open Set

variable {X : Type*} [MetricSpace X] {F G : X → X} {U V S : Set X}
  {c d : ℝ} {N : ℕ}

/-- Upper estimate after n returns for local error d and Lipschitz constant 1+c. -/
def error (c d : ℝ) (n : ℕ) : ℝ := n * d * Real.exp (n * c)

/-- The majorant absorbs the one-step recurrence. -/
theorem error_step (hc : 0 ≤ c) (hd : 0 ≤ d) (n : ℕ) :
    (1+c) * error c d n + d ≤ error c d (n+1) := by
  unfold error
  rw [Nat.cast_succ]
  have h : 1+c ≤ Real.exp c := by simpa [add_comm] using Real.add_one_le_exp c
  have h' : 1 ≤ Real.exp ((n+1:ℝ)*c) := Real.one_le_exp (by positivity)
  calc
    _ ≤ Real.exp c * (n * d * Real.exp (n*c)) + d * Real.exp ((n+1:ℝ)*c) :=
      add_le_add (mul_le_mul_of_nonneg_right h (by positivity)) (le_mul_of_one_le_right hd h')
    _ = _ := by rw [add_mul (n:ℝ) 1 c, one_mul, Real.exp_add]; ring

/-- The majorant increases with the horizon. -/
theorem error_mono (hc : 0 ≤ c) (hd : 0 ≤ d) : Monotone (error c d) := by
  intro n m h
  have hn : (n:ℝ) ≤ m := Nat.cast_le.mpr h
  exact mul_le_mul (mul_le_mul_of_nonneg_right hn hd)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn hc))
    (Real.exp_pos _).le (by positivity)

private theorem time_error {ε L K T r : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (n : ℕ) (ht : n * ε ≤ T) :
    error (L*ε) (K*(ε*r)) n ≤ T*K*Real.exp (T*L)*r := by
  have ht' : 0 ≤ T := le_trans (by positivity) ht
  unfold error
  rw [show (n:ℝ) * (L*ε) = n*ε*L by ring,
    show (n:ℝ) * (K*(ε*r)) = n*ε*K*r by ring, mul_right_comm (T*K) (Real.exp (T*L)) r]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hK) hr)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht hL))
    (Real.exp_pos _).le (by positivity)

/-- Over n steps of size ε, a quadratic local error becomes linear in ε
for a fixed upper bound T on nε. -/
theorem scaled_error {ε L K T : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (n : ℕ) (ht : n * ε ≤ T) :
    error (L*ε) (K*ε^2) n ≤ T*K*Real.exp (T*L)*ε := by
  simpa only [sq] using time_error hε hε hL hK n ht

/-- On V only, F is close to G and G is Lipschitz. The reference orbit
stays in U. A buffer around U therefore keeps the actual orbit inside V
for a whole comparison block. -/
theorem shadow (hc : 0 ≤ c) (hd : 0 ≤ d) (flow : MapsTo G U U)
    (buffer : ∀ y ∈ U, ∀ x, dist x y ≤ error c d N → x ∈ V)
    (step : ∀ x ∈ V, dist (F x) (G x) ≤ d)
    (lip : ∀ x ∈ V, ∀ y ∈ U, dist (G x) (G y) ≤ (1+c) * dist x y)
    {z : X} (hz : z ∈ U) (n : ℕ) (hn : n ≤ N) :
    dist (F^[n] z) (G^[n] z) ≤ error c d n ∧ F^[n] z ∈ V := by
  induction n with
  | zero =>
    have e : dist (F^[0] z) (G^[0] z) ≤ error c d 0 := by simp [error]
    exact ⟨e, buffer _ hz _ (e.trans (error_mono hc hd hn))⟩
  | succ n ih =>
    obtain ⟨e, hv⟩ := ih (Nat.le_of_succ_le hn)
    have b : dist (F^[n+1] z) (G^[n+1] z) ≤ error c d (n+1) := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      apply (dist_triangle _ (G (F^[n] z)) _).trans
      apply le_trans (add_le_add (step _ hv) (lip _ hv _ (flow.iterate n hz)))
      rw [add_comm]
      exact (add_le_add_left (mul_le_mul_of_nonneg_left e (by positivity)) _).trans
        (error_step hc hd n)
    exact ⟨b, buffer _ (flow.iterate (n+1) hz) _ (b.trans (error_mono hc hd hn))⟩

/-- A disk S inside U is assumed invariant only under the N-th return.
Control of intermediate returns then suffices forever. -/
theorem island (hc : 0 ≤ c) (hd : 0 ≤ d) (flow : MapsTo G U U)
    (buffer : ∀ y ∈ U, ∀ x, dist x y ≤ error c d N → x ∈ V)
    (step : ∀ x ∈ V, dist (F x) (G x) ≤ d)
    (lip : ∀ x ∈ V, ∀ y ∈ U, dist (G x) (G y) ≤ (1+c) * dist x y)
    (hN : 0 < N) (sub : S ⊆ U) (block : MapsTo (F^[N]) S S)
    {z : X} (hz : z ∈ S) (n : ℕ) : F^[n] z ∈ V := by
  rw [← Nat.mod_add_div n N, Function.iterate_add_apply, Function.iterate_mul]
  exact (shadow hc hd flow buffer step lip (sub (block.iterate (n/N) hz)) _
    (Nat.mod_lt n hN).le).2

/-- A usable smallness test for one fixed time scale T. The constants
in the threshold do not depend on the choice of N in the time window.
The invariant disk for the iterate remains an external input. -/
theorem scaled_island {ε L K T ρ : ℝ}
    (hε : 0 ≤ ε) (hL : 0 ≤ L) (hK : 0 ≤ K) (hN : 0 < N)
    (time : N * ε ≤ T) (small : T*K*Real.exp (T*L)*ε ≤ ρ)
    (flow : MapsTo G U U) (buffer : ∀ y ∈ U, ∀ x, dist x y ≤ ρ → x ∈ V)
    (step : ∀ x ∈ V, dist (F x) (G x) ≤ K*ε^2)
    (lip : ∀ x ∈ V, ∀ y ∈ U, dist (G x) (G y) ≤ (1+L*ε) * dist x y)
    (sub : S ⊆ U) (block : MapsTo (F^[N]) S S)
    {z : X} (hz : z ∈ S) (n : ℕ) : F^[n] z ∈ V := by
  have margin := (scaled_error hε hL hK N time).trans small
  exact island (mul_nonneg hL hε) (mul_nonneg hK (sq_nonneg ε)) flow
    (fun y hy x hxy => buffer y hy x (hxy.trans margin)) step lip hN sub block hz n

/-- Magnetic scaling: a cubic error per step at time scale r² gives
an order-r accumulated error on a fixed comparison interval. -/
theorem magnetic_error {r L K T : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (n : ℕ) (ht : n * r^2 ≤ T) :
    error (L*r^2) (K*r^3) n ≤ T*K*Real.exp (T*L)*r := by
  simpa only [show r^2 * r = r^3 by ring] using time_error hr (sq_nonneg r) hL hK n ht

/-- A uniformly positive lower bound on bounce duration precludes infinitely
many returns in finite time. -/
theorem between (t : ℕ → ℝ) (start : t 0 = 0) {δ : ℝ} (hδ : 0 < δ)
    (dur : ∀ n, t n + δ ≤ t (n+1)) {s : ℝ} (hs : 0 ≤ s) :
    ∃ n, s ∈ Icc (t n) (t (n+1)) := by
  have bound (n : ℕ) : n * δ ≤ t n := by
    induction n with
    | zero => simp [start]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add_left ih _).trans (dur n)
  obtain ⟨m, hm⟩ := exists_nat_gt (s / δ)
  have stop : s ≤ t m := ((div_lt_iff₀ hδ).mp hm).le.trans (bound m)
  clear hm
  induction m with
  | zero =>
    refine ⟨0, start.symm ▸ hs, ?_⟩
    exact stop.trans ((le_add_of_nonneg_right hδ.le).trans (dur 0))
  | succ m ih =>
    rcases le_total s (t m) with h | h
    · exact ih h
    · exact ⟨m,h,stop⟩

omit [MetricSpace X] in
/-- A single-flight safety estimate for section starts in V now covers the
entire forward trajectory. Flight durations may depend on the particle. -/
theorem all_times {Y : Type*} {safe : Set Y} {path : ℝ → Y} {z : X}
    (returns : ∀ n : ℕ, F^[n] z ∈ V) (t : ℕ → ℝ) (start : t 0 = 0)
    {δ : ℝ} (hδ : 0 < δ) (dur : ∀ n, t n + δ ≤ t (n+1))
    (flight : ∀ n : ℕ, F^[n] z ∈ V → MapsTo path (Icc (t n) (t (n+1))) safe) :
    MapsTo path (Ici 0) safe := by
  intro s hs
  obtain ⟨n,hn⟩ := between t start hδ dur hs
  exact flight n (returns n) hn

/-- A nontrivial two-return test. The actual reflection fails to preserve
the starting interval in one step. The reference reflection preserves it. -/
theorem reflection_island {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) (n : ℕ) :
    (fun x : ℝ => 1/4-x)^[n] z ∈ Icc (-3/2:ℝ) (3/2) := by
  refine island (G := fun x : ℝ => -x) (N := 2) (U := Icc (-1:ℝ) 1)
    (c := 0) (d := 1/4) le_rfl (by norm_num) ?_ ?_ ?_ ?_ (by norm_num)
    (Subset.refl _) ?_ hz n
  · intro x hx
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · intro y hy x hxy
    norm_num [error, Real.dist_eq] at hxy
    constructor <;> linarith [hy.1, hy.2, (abs_le.mp hxy).1, (abs_le.mp hxy).2]
  · intro x _
    rw [Real.dist_eq]
    norm_num
  · intro x _ y _
    simp
  · intro x hx
    simpa [Function.iterate_succ_apply'] using hx

/-- Thus requiring invariance under the first return would strengthen the
hypotheses even for an isometric model. -/
theorem reflection_leaves : ¬ MapsTo (fun x : ℝ => 1/4-x) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) := by
  intro h
  have bad := h (left_mem_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1))
  norm_num at bad

end PlasmaLean.Circular.Bounce
