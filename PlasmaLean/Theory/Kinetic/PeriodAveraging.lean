/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# First-order averaging over one frozen period

This file is first-order averaging in a discrete, one-period form. A **frozen** flow `x' = F x`
has an invariant `I` (`dI · F = 0`). The **perturbed** flow is `y' = F y + ε G y`. Along the
perturbed flow `I` changes at the rate `ε ψ(y)`, `ψ = dI · G`, which is of first order in `ε`.
Compare `y` with the frozen orbit `x` that starts at the same point. If the frozen forcing
`φ(t) = ψ(x(t))` has zero mean over the segment `[a, b]` (it has a primitive `Ψ` with
`Ψ b = Ψ a`; in applications `[a, b]` is one period of the frozen orbit), then the first-order
part cancels and what remains is `ε (ψ(y) − ψ(x))`, which is of second order because
`y − x = O(ε)` on the segment. So the invariant of the frozen flow changes by second order in
`ε` over each frozen period.

* `Segment`: the hypotheses on one segment, with a supplied bound `δ` on the distance between
  the perturbed and the frozen orbit.
* `one_period_of_dist`: `|I (y b) − I (y a)| ≤ |ε| ℓ δ (b − a)` on a `Segment`.
* `GronwallSegment`: the same with the distance bound replaced by its source: both orbits lie in
  a set where `F` is `K`-Lipschitz, the frozen orbit solves the frozen equation and starts at
  `y a`, and `‖G‖ ≤ g` on the perturbed orbit.
* `dist_le_gronwall`, `GronwallSegment.toSegment`: Grönwall's inequality gives
  `δ = gronwallBound 0 K (|ε| g) P` on a segment of length at most `P`.
* `one_period`: `|I (y b) − I (y a)| ≤ |ε| ℓ gronwallBound 0 K (|ε| g) (b − a) (b − a)`.
  Since `gronwallBound 0 K (|ε| g) T` is `|ε| g (exp (K T) − 1)/K` (or `|ε| g T` if `K = 0`),
  this is of size `ε²`.
* `chain`, `chain_gronwall`: the sum over consecutive segments with nodes `τ 0 ≤ … ≤ τ N`, each
  segment with its own frozen orbit: `|I (y (τ N)) − I (y (τ 0))| ≤ |ε| ℓ δ (τ N − τ 0)`.
* `example_rotation`: a sanity example in `ℝ × ℝ × ℝ` with `ε` arbitrary, showing that the
  hypotheses of `Segment` can be satisfied with `ε ≠ 0`.

## What is assumed

The zero-mean hypothesis (`Ψ b = Ψ a`), the Lipschitz constants `ℓ` and `K`, the bound `g`, and
the solutions themselves are inputs. The frozen forcing `φ` is a separate function so that the
derivative of `I` is needed on the perturbed orbit only; the hypothesis
`|dI (y t) (G (y t)) − φ t| ≤ ℓ dist (y t) (x t)` is how it is tied to `ψ ∘ x`.

The intended use is the bounce action of a guiding centre: the frozen flow is the motion along
a field line, the perturbation is the cross-field drift, and the zero mean of the frozen forcing
over a bounce period is the structural identity behind the second adiabatic invariant. Nothing
in this file proves that identity; here it is a hypothesis.

The continuous form with a corrector defined on phase space is
`AveragedConfinement.displacement_le`; the present file needs the primitive along one frozen
orbit only.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Kinetic.PeriodAveraging
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Hypotheses of one-period averaging on the segment `[a, b]`, with a supplied bound `δ` on
the distance between the perturbed orbit `y` and the frozen orbit `x`. The frozen forcing is
`φ` and `Ψ` is a primitive of it with equal values at the two ends. -/
structure Segment (I : E → ℝ) (dI : E → E →L[ℝ] ℝ) (F G : E → E) (ε ℓ δ : ℝ) (y : ℝ → E)
    (a b : ℝ) (x : ℝ → E) (φ Ψ : ℝ → ℝ) : Prop where
  /-- The segment is oriented. -/
  le : a ≤ b
  /-- The Lipschitz constant of the forcing is nonnegative. -/
  nonneg : 0 ≤ ℓ
  /-- `y` solves the perturbed equation. -/
  perturbed : ∀ t ∈ Icc a b, HasDerivAt y (F (y t) + ε • G (y t)) t
  /-- The perturbed orbit stays within `δ` of the frozen orbit. -/
  close : ∀ t ∈ Icc a b, dist (y t) (x t) ≤ δ
  /-- `I` is differentiable along the perturbed orbit. -/
  diff : ∀ t ∈ Icc a b, HasFDerivAt I (dI (y t)) (y t)
  /-- `I` is invariant under the frozen field. -/
  invariant : ∀ t ∈ Icc a b, dI (y t) (F (y t)) = 0
  /-- The forcing on the perturbed orbit is close to the frozen forcing. -/
  forcing : ∀ t ∈ Icc a b, |dI (y t) (G (y t)) - φ t| ≤ ℓ * dist (y t) (x t)
  /-- `Ψ` is a primitive of the frozen forcing. -/
  primitive : ∀ t ∈ Icc a b, HasDerivAt Ψ (φ t) t
  /-- The frozen forcing has zero mean over the segment. -/
  mean : Ψ b = Ψ a

/-- Hypotheses of one-period averaging on `[a, b]` in which the distance between the orbits is
not supplied: `x` solves the frozen equation from `y a`, both orbits lie in a set `s` on which
`F` is `K`-Lipschitz, and `‖G‖ ≤ g` on the perturbed orbit. -/
structure GronwallSegment (I : E → ℝ) (dI : E → E →L[ℝ] ℝ) (F G : E → E) (ε ℓ : ℝ)
    (K : NNReal) (g : ℝ) (s : Set E) (y : ℝ → E) (a b : ℝ) (x : ℝ → E) (φ Ψ : ℝ → ℝ) :
    Prop where
  /-- The segment is oriented. -/
  le : a ≤ b
  /-- The Lipschitz constant of the forcing is nonnegative. -/
  nonneg : 0 ≤ ℓ
  /-- `y` solves the perturbed equation. -/
  perturbed : ∀ t ∈ Icc a b, HasDerivAt y (F (y t) + ε • G (y t)) t
  /-- `x` solves the frozen equation. -/
  frozen : ∀ t ∈ Icc a b, HasDerivAt x (F (x t)) t
  /-- The two orbits start at the same point. -/
  start : x a = y a
  /-- The perturbed orbit lies in `s`. -/
  mem_perturbed : ∀ t ∈ Icc a b, y t ∈ s
  /-- The frozen orbit lies in `s`. -/
  mem_frozen : ∀ t ∈ Icc a b, x t ∈ s
  /-- The frozen field is Lipschitz on `s`. -/
  lipschitz : LipschitzOnWith K F s
  /-- The perturbing field is bounded on the perturbed orbit. -/
  bound : ∀ t ∈ Icc a b, ‖G (y t)‖ ≤ g
  /-- `I` is differentiable along the perturbed orbit. -/
  diff : ∀ t ∈ Icc a b, HasFDerivAt I (dI (y t)) (y t)
  /-- `I` is invariant under the frozen field. -/
  invariant : ∀ t ∈ Icc a b, dI (y t) (F (y t)) = 0
  /-- The forcing on the perturbed orbit is close to the frozen forcing. -/
  forcing : ∀ t ∈ Icc a b, |dI (y t) (G (y t)) - φ t| ≤ ℓ * dist (y t) (x t)
  /-- `Ψ` is a primitive of the frozen forcing. -/
  primitive : ∀ t ∈ Icc a b, HasDerivAt Ψ (φ t) t
  /-- The frozen forcing has zero mean over the segment. -/
  mean : Ψ b = Ψ a

variable {I : E → ℝ} {dI : E → E →L[ℝ] ℝ} {F G : E → E} {ε ℓ δ g a b P : ℝ} {K : NNReal}
  {s : Set E} {y x : ℝ → E} {φ Ψ : ℝ → ℝ}

/-- **One-period averaging with a supplied distance bound.** If the frozen forcing has zero mean
over `[a, b]` and the perturbed orbit stays within `δ` of the frozen one, the invariant of the
frozen flow moves by at most `|ε| ℓ δ (b − a)`. -/
theorem one_period_of_dist (h : Segment I dI F G ε ℓ δ y a b x φ Ψ) :
    |I (y b) - I (y a)| ≤ |ε| * ℓ * δ * (b - a) := by
  have key := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => I (y t) - ε * Ψ t) (f' := fun t => ε * (dI (y t) (G (y t)) - φ t))
    (C := |ε| * ℓ * δ)
    (fun t ht => by
      have d := ((h.diff t ht).comp_hasDerivAt t (h.perturbed t ht)).sub
        ((h.primitive t ht).const_mul ε)
      have value : dI (y t) (F (y t) + ε • G (y t)) - ε * φ t =
          ε * (dI (y t) (G (y t)) - φ t) := by
        rw [map_add, map_smul, h.invariant t ht, smul_eq_mul]
        ring
      rw [value] at d
      exact d.hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((h.forcing t ht).trans
        (mul_le_mul_of_nonneg_left (h.close t ht) h.nonneg)) (abs_nonneg ε))
    (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le)
  have eq : I (y b) - ε * Ψ b - (I (y a) - ε * Ψ a) = I (y b) - I (y a) := by
    rw [h.mean]
    ring
  simpa only [eq, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h.le)] using key

/-- **Distance between the perturbed and the frozen orbit.** Grönwall's inequality on a segment
of length at most `P`. -/
theorem dist_le_gronwall (h : GronwallSegment I dI F G ε ℓ K g s y a b x φ Ψ)
    (hP : b - a ≤ P) : ∀ t ∈ Icc a b, dist (y t) (x t) ≤ gronwallBound 0 K (|ε| * g) P := by
  have hg : 0 ≤ g := (norm_nonneg _).trans (h.bound a (left_mem_Icc.mpr h.le))
  have sub : Ico a b ⊆ Icc a b := Ico_subset_Icc_self
  have key := dist_le_of_approx_trajectories_ODE_of_mem (v := fun _ => F) (s := fun _ => s)
    (K := K) (f := y) (g := x) (f' := fun t => F (y t) + ε • G (y t))
    (g' := fun t => F (x t)) (a := a) (b := b) (εf := |ε| * g) (εg := 0) (δ := 0)
    (fun _ _ => h.lipschitz)
    (fun t ht => (h.perturbed t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h.perturbed t (sub ht)).hasDerivWithinAt)
    (fun t ht => by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (h.bound t (sub ht)) (abs_nonneg ε))
    (fun t ht => h.mem_perturbed t (sub ht))
    (fun t ht => (h.frozen t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h.frozen t (sub ht)).hasDerivWithinAt)
    (fun t _ => by rw [dist_self])
    (fun t ht => h.mem_frozen t (sub ht))
    (by rw [h.start, dist_self])
  intro t ht
  have mono := gronwallBound_mono (δ := 0) (K := K) (ε := |ε| * g) le_rfl
    (mul_nonneg (abs_nonneg ε) hg) K.coe_nonneg
  refine (key t ht).trans ?_
  rw [add_zero]
  exact mono (by linarith only [ht.2, hP])

/-- A Grönwall segment of length at most `P` is a segment with
`δ = gronwallBound 0 K (|ε| g) P`. -/
theorem GronwallSegment.toSegment (h : GronwallSegment I dI F G ε ℓ K g s y a b x φ Ψ)
    (hP : b - a ≤ P) :
    Segment I dI F G ε ℓ (gronwallBound 0 K (|ε| * g) P) y a b x φ Ψ where
  le := h.le
  nonneg := h.nonneg
  perturbed := h.perturbed
  close := dist_le_gronwall h hP
  diff := h.diff
  invariant := h.invariant
  forcing := h.forcing
  primitive := h.primitive
  mean := h.mean

/-- **One-period averaging.** If the frozen forcing has zero mean over `[a, b]`, the invariant
of the frozen flow moves along the perturbed flow by at most
`|ε| ℓ gronwallBound 0 K (|ε| g) (b − a) (b − a)`, which is of second order in `ε`. -/
theorem one_period (h : GronwallSegment I dI F G ε ℓ K g s y a b x φ Ψ) :
    |I (y b) - I (y a)| ≤ |ε| * ℓ * gronwallBound 0 K (|ε| * g) (b - a) * (b - a) :=
  one_period_of_dist (h.toSegment le_rfl)

/-- **One-period averaging**, with the hypotheses written out. -/
theorem one_period' (hab : a ≤ b) (hℓ : 0 ≤ ℓ)
    (perturbed : ∀ t ∈ Icc a b, HasDerivAt y (F (y t) + ε • G (y t)) t)
    (frozen : ∀ t ∈ Icc a b, HasDerivAt x (F (x t)) t) (start : x a = y a)
    (hy : ∀ t ∈ Icc a b, y t ∈ s) (hx : ∀ t ∈ Icc a b, x t ∈ s)
    (lipschitz : LipschitzOnWith K F s) (bound : ∀ t ∈ Icc a b, ‖G (y t)‖ ≤ g)
    (diff : ∀ t ∈ Icc a b, HasFDerivAt I (dI (y t)) (y t))
    (invariant : ∀ t ∈ Icc a b, dI (y t) (F (y t)) = 0)
    (forcing : ∀ t ∈ Icc a b, |dI (y t) (G (y t)) - φ t| ≤ ℓ * dist (y t) (x t))
    (primitive : ∀ t ∈ Icc a b, HasDerivAt Ψ (φ t) t) (mean : Ψ b = Ψ a) :
    |I (y b) - I (y a)| ≤ |ε| * ℓ * gronwallBound 0 K (|ε| * g) (b - a) * (b - a) :=
  one_period ⟨hab, hℓ, perturbed, frozen, start, hy, hx, lipschitz, bound, diff, invariant,
    forcing, primitive, mean⟩

/-- **Averaging over consecutive segments.** With nodes `τ 0 ≤ τ 1 ≤ … ≤ τ N` and on each
segment `[τ n, τ (n+1)]` its own frozen orbit with zero-mean forcing and distance bound `δ`,
the invariant moves by at most `|ε| ℓ δ (τ N − τ 0)`. -/
theorem chain {τ : ℕ → ℝ} {X : ℕ → ℝ → E} {φs Ψs : ℕ → ℝ → ℝ} {N : ℕ}
    (seg : ∀ n < N, Segment I dI F G ε ℓ δ y (τ n) (τ (n + 1)) (X n) (φs n) (Ψs n)) :
    |I (y (τ N)) - I (y (τ 0))| ≤ |ε| * ℓ * δ * (τ N - τ 0) := by
  induction N with
  | zero => simp only [sub_self, abs_zero, mul_zero, le_refl]
  | succ N ih =>
    have h₁ := ih fun n hn => seg n (Nat.lt_succ_of_lt hn)
    have h₂ := one_period_of_dist (seg N (Nat.lt_succ_self N))
    have tri : |I (y (τ (N + 1))) - I (y (τ 0))| ≤
        |I (y (τ (N + 1))) - I (y (τ N))| + |I (y (τ N)) - I (y (τ 0))| :=
      abs_sub_le _ _ _
    have split : |ε| * ℓ * δ * (τ (N + 1) - τ 0) =
        |ε| * ℓ * δ * (τ (N + 1) - τ N) + |ε| * ℓ * δ * (τ N - τ 0) := by ring
    rw [split]
    exact tri.trans (add_le_add h₂ h₁)

/-- **Averaging over consecutive segments, Grönwall form.** If every segment has length at most
`P` and satisfies the hypotheses of `one_period`, the invariant moves by at most
`|ε| ℓ gronwallBound 0 K (|ε| g) P (τ N − τ 0)`. -/
theorem chain_gronwall {τ : ℕ → ℝ} {X : ℕ → ℝ → E} {φs Ψs : ℕ → ℝ → ℝ} {N : ℕ}
    (seg : ∀ n < N,
      GronwallSegment I dI F G ε ℓ K g s y (τ n) (τ (n + 1)) (X n) (φs n) (Ψs n))
    (len : ∀ n < N, τ (n + 1) - τ n ≤ P) :
    |I (y (τ N)) - I (y (τ 0))| ≤ |ε| * ℓ * gronwallBound 0 K (|ε| * g) P * (τ N - τ 0) :=
  chain fun n hn => (seg n hn).toSegment (len n hn)

/-! ### A sanity example

State `(u, c, s) ∈ ℝ × ℝ × ℝ`. The frozen field `(0, -s, c)` rotates the pair `(c, s)` and
keeps `u`; the perturbing field is `(c, 0, 0)`; the invariant is `u`. The frozen orbit
`(u₀, cos t, sin t)` has forcing `cos t`, of zero mean over `[0, 2π]`, and the perturbed orbit
is `(u₀ + ε sin t, cos t, sin t)`. -/

/-- The frozen field of the example: rotation of the last two coordinates. -/
def rotF (e : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (0, -e.2.2, e.2.1)

/-- The perturbing field of the example. -/
def rotG (e : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (e.2.1, 0, 0)

/-- The perturbed orbit of the example. -/
def rotY (u₀ ε : ℝ) (t : ℝ) : ℝ × ℝ × ℝ := (u₀ + ε * Real.sin t, Real.cos t, Real.sin t)

/-- The frozen orbit of the example. -/
def rotX (u₀ : ℝ) (t : ℝ) : ℝ × ℝ × ℝ := (u₀, Real.cos t, Real.sin t)

/-- The example satisfies the hypotheses of one-period averaging for every `ε`, with `ℓ = 1`
and `δ = |ε|`. -/
theorem example_segment (u₀ ε : ℝ) :
    Segment (fun e : ℝ × ℝ × ℝ => e.1) (fun _ => ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
      rotF rotG ε 1 |ε| (rotY u₀ ε) 0 (2 * Real.pi) (rotX u₀) Real.cos Real.sin where
  le := by positivity
  nonneg := zero_le_one
  perturbed t _ := by
    have h := (((Real.hasDerivAt_sin t).const_mul ε).const_add u₀).prodMk
      ((Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t))
    have value : rotF (rotY u₀ ε t) + ε • rotG (rotY u₀ ε t) =
        (ε * Real.cos t, -Real.sin t, Real.cos t) := by
      simp [rotF, rotG, rotY]
    rw [value]
    exact h
  close t _ := by
    have h : dist (rotY u₀ ε t) (rotX u₀ t) = |ε * Real.sin t| := by
      simp only [rotY, rotX, Prod.dist_eq, dist_self_add_left, norm_mul, Real.norm_eq_abs,
        dist_self, abs_mul, sup_eq_left]
      positivity
    rw [h, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg ε) (Real.abs_sin_le_one t)
  diff t _ := hasFDerivAt_fst
  invariant t _ := rfl
  forcing t _ := by
    have h : (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (rotG (rotY u₀ ε t)) - Real.cos t = 0 := by
      simp [rotG, rotY]
    rw [h, abs_zero, one_mul]
    exact dist_nonneg
  primitive t _ := Real.hasDerivAt_sin t
  mean := by rw [Real.sin_two_pi, Real.sin_zero]

/-- **Sanity example.** One-period averaging applied to the rotation example: the invariant `u`
moves by at most `|ε| · 1 · |ε| · 2π` over one period. (In this example it does not move at
all; the point is that the hypotheses hold with `ε ≠ 0`.) -/
theorem example_rotation (u₀ ε : ℝ) :
    |(rotY u₀ ε (2 * Real.pi)).1 - (rotY u₀ ε 0).1| ≤ |ε| * 1 * |ε| * (2 * Real.pi - 0) :=
  one_period_of_dist (example_segment u₀ ε)

end PlasmaLean.Kinetic.PeriodAveraging
