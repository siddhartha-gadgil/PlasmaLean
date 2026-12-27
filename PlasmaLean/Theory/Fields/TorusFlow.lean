/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.Topology.Instances.Int
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Flows of doubly periodic vector fields on the plane

A `C¹` vector field `V` on `ℝ²` that is periodic under the integer lattice `ℤ²` is bounded and
globally Lipschitz, so it has a global flow `flow hV t p` (`exists_sol`, `flow`). The flow
commutes with lattice translations (`flow_add_latt`), is Lipschitz in the initial point
(`dist_flow_le`) and moves points at bounded speed (`norm_flow_sub_le`).

A function `U` with `dU(V) = 1` grows at unit rate along the flow (`add_of_fderiv_eq_one`); a
function with `dH(V) = 0` is conserved (`const_of_fderiv_eq_zero`). A primitive of a periodic
one-form changes by a constant under each lattice translation (`exists_shift_const`).

**Common period** (`common_period`). Let `Fix s` be the set of points that return to themselves
modulo `ℤ²` after time `s`. If every `Fix s` is open, some point returns after a time `s₀ ≠ 0`,
and the flow admits a function `U` with `dU(V) = 1`, then there is `A > 0` such that for every
point the return times are exactly the multiples of `A`. Each `Fix s` is closed, so connectedness
of the plane makes it empty or everything; the return times form a subgroup of `ℝ` in which `0`
is isolated, by the unit growth of `U`, hence a cyclic subgroup.

This is the dynamical skeleton of the orbit-closure argument for Theorem 1.2 of the
exterior-rigidity manuscript (N-221); see `EmbeddedMagneticTorus`.
-/

open Set Filter Topology Metric
open scoped NNReal

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.TorusFlow

/-- The parameter plane. -/
abbrev P := ℝ × ℝ

/-! ## The integer lattice -/

/-- The integer lattice `ℤ² ⊂ ℝ²`. -/
def latt : Set P := {k | ∃ m n : ℤ, k = ((m : ℝ), (n : ℝ))}

theorem zero_mem_latt : (0 : P) ∈ latt := ⟨0, 0, by ext <;> simp⟩

theorem add_mem_latt {k l : P} (hk : k ∈ latt) (hl : l ∈ latt) : k + l ∈ latt := by
  obtain ⟨m, n, rfl⟩ := hk
  obtain ⟨m', n', rfl⟩ := hl
  exact ⟨m + m', n + n', by simp⟩

theorem neg_mem_latt {k : P} (hk : k ∈ latt) : -k ∈ latt := by
  obtain ⟨m, n, rfl⟩ := hk
  exact ⟨-m, -n, by simp⟩

theorem sub_mem_latt {k l : P} (hk : k ∈ latt) (hl : l ∈ latt) : k - l ∈ latt := by
  rw [sub_eq_add_neg]; exact add_mem_latt hk (neg_mem_latt hl)

theorem latt_eq : latt = (range ((↑) : ℤ → ℝ)) ×ˢ (range ((↑) : ℤ → ℝ)) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨m, n, h⟩
    simp only [Prod.mk.injEq] at h
    exact ⟨⟨m, h.1.symm⟩, ⟨n, h.2.symm⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    exact ⟨m, n, by simp [hm, hn]⟩

theorem isClosed_latt : IsClosed latt := by
  rw [latt_eq]
  exact Int.isClosedEmbedding_coe_real.isClosed_range.prod
    Int.isClosedEmbedding_coe_real.isClosed_range

/-- A lattice vector of norm less than one is zero. -/
theorem latt_eq_zero {k : P} (hk : k ∈ latt) (h : ‖k‖ < 1) : k = 0 := by
  obtain ⟨m, n, rfl⟩ := hk
  rw [Prod.norm_def] at h
  have h1 : |(m : ℝ)| < 1 := by
    have := (le_max_left _ _).trans_lt h; rwa [Real.norm_eq_abs] at this
  have h2 : |(n : ℝ)| < 1 := by
    have := (le_max_right _ _).trans_lt h; rwa [Real.norm_eq_abs] at this
  have hm : m = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast h1)
  have hn : n = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast h2)
  simp [hm, hn]

/-- Every point is a lattice translate of a point of the unit square. -/
theorem exists_latt_sub_mem (p : P) :
    ∃ k ∈ latt, p - k ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  refine ⟨((⌊p.1⌋ : ℤ), (⌊p.2⌋ : ℤ)), ⟨_, _, rfl⟩, ?_, ?_⟩
  · simp only [Prod.fst_sub]
    exact ⟨by linarith [Int.floor_le p.1], by linarith [Int.lt_floor_add_one p.1]⟩
  · simp only [Prod.snd_sub]
    exact ⟨by linarith [Int.floor_le p.2], by linarith [Int.lt_floor_add_one p.2]⟩

/-! ## Periodic functions -/

/-- Invariance under the integer lattice. -/
def Periodic2 {α : Type*} (f : P → α) : Prop := ∀ p k, k ∈ latt → f (p + k) = f p

theorem Periodic2.exists_bound {E : Type*} [NormedAddCommGroup E] {f : P → E}
    (hf : Periodic2 f) (hc : Continuous f) : ∃ M, ∀ p, ‖f p‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨M, fun p => ?_⟩
  obtain ⟨k, hk, hmem⟩ := exists_latt_sub_mem p
  have := hM _ hmem
  rwa [← hf (p - k) k hk, sub_add_cancel] at this

theorem Periodic2.exists_isMax {f : P → ℝ} (hf : Periodic2 f) (hc : Continuous f) :
    ∃ p, ∀ q, f q ≤ f p := by
  obtain ⟨p, -, hp⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩ hc.continuousOn
  refine ⟨p, fun q => ?_⟩
  obtain ⟨k, hk, hmem⟩ := exists_latt_sub_mem q
  have : f (q - k) ≤ f p := hp hmem
  rwa [← hf (q - k) k hk, sub_add_cancel] at this

theorem Periodic2.fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : P → E}
    (hf : Periodic2 f) : Periodic2 (fderiv ℝ f) := by
  intro p k hk
  rw [← fderiv_comp_add_right]
  congr 1
  funext x
  exact hf x k hk

theorem Periodic2.comp {α β : Type*} {f : P → α} (hf : Periodic2 f) (g : α → β) :
    Periodic2 (g ∘ f) := fun p k hk => by simp [Function.comp, hf p k hk]

/-! ## Periodic vector fields -/

/-- A `C¹` vector field on the plane, periodic under `ℤ²`. -/
structure PField (V : P → P) : Prop where
  contDiff : ContDiff ℝ 1 V
  periodic : Periodic2 V

variable {V : P → P}

namespace PField

theorem exists_bound (hV : PField V) : ∃ M, 0 ≤ M ∧ ∀ p, ‖V p‖ ≤ M := by
  obtain ⟨M, hM⟩ := hV.periodic.exists_bound hV.contDiff.continuous
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

theorem exists_lipschitz (hV : PField V) : ∃ K : ℝ≥0, LipschitzWith K V := by
  obtain ⟨C, hC⟩ := hV.periodic.fderiv.exists_bound (hV.contDiff.continuous_fderiv one_ne_zero)
  refine ⟨⟨max C 0, le_max_right _ _⟩,
    lipschitzWith_of_nnNorm_fderiv_le (hV.contDiff.differentiable one_ne_zero) fun x => ?_⟩
  change ‖fderiv ℝ V x‖ ≤ max C 0
  exact (hC x).trans (le_max_left _ _)

/-- Local solutions on `[-T, T]` from Picard–Lindelöf with a ball of radius `M T`. -/
theorem exists_sol_Icc (hV : PField V) (p : P) (T : ℝ) (hT : 0 < T) :
    ∃ α : ℝ → P, α 0 = p ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt α (V (α t)) t := by
  obtain ⟨M, hM0, hM⟩ := hV.exists_bound
  obtain ⟨K, hK⟩ := hV.exists_lipschitz
  set L : ℝ≥0 := ⟨M, hM0⟩
  set Tn : ℝ≥0 := ⟨T, hT.le⟩
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  have hPL : IsPicardLindelof (fun _ => V) (tmin := -T) (tmax := T) ⟨0, h0⟩ p (L * Tn) 0 L K :=
    IsPicardLindelof.of_time_independent (fun x _ => hM x) hK.lipschitzOnWith (by
      simp only [NNReal.coe_mul, NNReal.coe_zero, sub_zero, sub_neg_eq_add, zero_add]
      change M * max T T ≤ M * T
      rw [max_self])
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨α, hα0, fun t ht => ?_⟩
  exact (hα t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Two solutions agreeing at one time agree everywhere. -/
theorem sol_unique (hV : PField V) {γ₁ γ₂ : ℝ → P} (h₁ : ∀ t, HasDerivAt γ₁ (V (γ₁ t)) t)
    (h₂ : ∀ t, HasDerivAt γ₂ (V (γ₂ t)) t) {t₀ : ℝ} (heq : γ₁ t₀ = γ₂ t₀) : γ₁ = γ₂ := by
  obtain ⟨K, hK⟩ := hV.exists_lipschitz
  exact ODE_solution_unique_univ (v := fun _ => V) (s := fun _ => univ) (K := K)
    (fun _ => hK.lipschitzOnWith) (fun t => ⟨h₁ t, trivial⟩) (fun t => ⟨h₂ t, trivial⟩) heq

/-- **Global existence.** -/
theorem exists_sol (hV : PField V) (p : P) :
    ∃ γ : ℝ → P, γ 0 = p ∧ ∀ t, HasDerivAt γ (V (γ t)) t := by
  obtain ⟨K, hK⟩ := hV.exists_lipschitz
  have hα := fun n : ℕ => hV.exists_sol_Icc p ((n : ℝ) + 1) (by positivity)
  choose α hα0 hα using hα
  have hagree : ∀ n m : ℕ, n ≤ m → EqOn (α n) (α m) (Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1)) := by
    intro n m hnm
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => univ) (K := K)
      (fun _ _ => hK.lipschitzOnWith) (t₀ := 0) ⟨by linarith, by linarith⟩
      (fun t ht => ⟨hα n t ht, trivial⟩)
      (fun t ht => ⟨hα m t ⟨by linarith [ht.1], by linarith [ht.2]⟩, trivial⟩) ?_
    rw [hα0, hα0]
  let N : ℝ → ℕ := fun t => ⌈|t|⌉₊
  have hN : ∀ t, |t| ≤ N t := fun t => Nat.le_ceil _
  have hmemN : ∀ t, t ∈ Ioo (-((N t : ℝ) + 1)) ((N t : ℝ) + 1) := fun t => by
    have := hN t
    exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hγeq : ∀ n : ℕ, ∀ s ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1), α (N s) s = α n s := by
    intro n s hs
    rcases le_total (N s) n with h | h
    · exact hagree (N s) n h (hmemN s)
    · exact (hagree n (N s) h hs).symm
  refine ⟨fun t => α (N t) t, ?_, fun t => ?_⟩
  · have := hγeq 0 0 ⟨by norm_num, by norm_num⟩
    simp only at this ⊢
    rw [this, hα0]
  · have h1 := hα (N t) t (hmemN t)
    refine (h1.congr_of_eventuallyEq ?_)
    · filter_upwards [Ioo_mem_nhds (hmemN t).1 (hmemN t).2] with s hs
      exact hγeq (N t) s hs

end PField

/-! ## The flow -/

/-- The global flow of a periodic `C¹` field. -/
def flow (hV : PField V) (t : ℝ) (p : P) : P := (hV.exists_sol p).choose t

variable (hV : PField V)

@[simp] theorem flow_zero (p : P) : flow hV 0 p = p := (hV.exists_sol p).choose_spec.1

theorem hasDerivAt_flow (p : P) (t : ℝ) : HasDerivAt (fun s => flow hV s p) (V (flow hV t p)) t :=
  (hV.exists_sol p).choose_spec.2 t

/-- Any global solution is a flow line. -/
theorem eq_flow {γ : ℝ → P} (hγ : ∀ t, HasDerivAt γ (V (γ t)) t) : γ = fun t => flow hV t (γ 0) :=
  hV.sol_unique hγ (hasDerivAt_flow hV _) (t₀ := 0) (by simp)

theorem flow_add (s t : ℝ) (p : P) : flow hV (s + t) p = flow hV t (flow hV s p) := by
  have h := eq_flow hV (γ := fun t => flow hV (s + t) p) fun t => by
    simpa using (hasDerivAt_flow hV p (s + t)).comp_const_add s t
  have := congrFun h t
  simpa using this

theorem flow_neg_flow (t : ℝ) (p : P) : flow hV (-t) (flow hV t p) = p := by
  rw [← flow_add, add_neg_cancel, flow_zero]

theorem flow_flow_neg (t : ℝ) (p : P) : flow hV t (flow hV (-t) p) = p := by
  rw [← flow_add, neg_add_cancel, flow_zero]

theorem flow_add_latt (t : ℝ) (p : P) {k : P} (hk : k ∈ latt) :
    flow hV t (p + k) = flow hV t p + k := by
  have h := eq_flow hV (γ := fun t => flow hV t p + k) fun t => by
    rw [hV.periodic _ k hk]
    exact (hasDerivAt_flow hV p t).add_const k
  have := congrFun h t
  simp only [flow_zero] at this
  exact this.symm

theorem flow_sub_latt (t : ℝ) (p : P) {k : P} (hk : k ∈ latt) :
    flow hV t (p - k) = flow hV t p - k := by
  have := flow_add_latt hV t (p - k) hk
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

theorem continuous_flow_time (p : P) : Continuous fun t => flow hV t p :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_flow hV p t).continuousAt

/-- **Bounded speed.** -/
theorem norm_flow_sub_le {M : ℝ} (hM : ∀ p, ‖V p‖ ≤ M) (p : P) (s t : ℝ) :
    ‖flow hV t p - flow hV s p‖ ≤ M * |t - s| := by
  have := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => flow hV t p) (fun x _ => (hasDerivAt_flow hV p x).hasDerivWithinAt)
    (fun x _ => hM _) (mem_univ s) (mem_univ t)
  simpa [Real.norm_eq_abs] using this

/-- **Lipschitz dependence on the initial point**, forward in time. -/
theorem dist_flow_le_of_nonneg {K : ℝ≥0} (hK : LipschitzWith K V) (p q : P) {t : ℝ}
    (ht : 0 ≤ t) : dist (flow hV t p) (flow hV t q) ≤ dist p q * Real.exp (K * t) := by
  have := dist_le_of_trajectories_ODE (v := fun _ => V) (K := K) (a := 0) (b := t)
    (f := fun s => flow hV s p) (g := fun s => flow hV s q) (fun _ => hK)
    (continuous_flow_time hV p).continuousOn
    (fun s _ => (hasDerivAt_flow hV p s).hasDerivWithinAt)
    (continuous_flow_time hV q).continuousOn
    (fun s _ => (hasDerivAt_flow hV q s).hasDerivWithinAt) (δ := dist p q) (by simp) t
    ⟨ht, le_rfl⟩
  simpa using this

/-- **Lipschitz dependence on the initial point.** -/
theorem dist_flow_le {K : ℝ≥0} (hK : LipschitzWith K V) (p q : P) (t : ℝ) :
    dist (flow hV t p) (flow hV t q) ≤ dist p q * Real.exp (K * |t|) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; exact dist_flow_le_of_nonneg hV hK p q ht
  · -- backward in time: `s ↦ flow (-s)` solves the reversed field
    have hK' : LipschitzWith K (fun x => -V x) := by
      intro x y; simpa [edist_neg_neg] using hK x y
    have hd : ∀ r : P, ∀ s, HasDerivAt (fun s => flow hV (-s) r) (-V (flow hV (-s) r)) s :=
      fun r s => by
        have := (hasDerivAt_flow hV r (-s)).scomp s (hasDerivAt_neg s)
        simpa [Function.comp_def] using this
    have hcont : ∀ r : P, Continuous fun s => flow hV (-s) r := fun r =>
      (continuous_flow_time hV r).comp continuous_neg
    have := dist_le_of_trajectories_ODE (v := fun _ x => -V x) (K := K) (a := 0) (b := -t)
      (f := fun s => flow hV (-s) p) (g := fun s => flow hV (-s) q) (fun _ => hK')
      (hcont p).continuousOn (fun s _ => (hd p s).hasDerivWithinAt)
      (hcont q).continuousOn (fun s _ => (hd q s).hasDerivWithinAt) (δ := dist p q) (by simp) (-t)
      ⟨by linarith, le_rfl⟩
    rw [abs_of_nonpos ht]
    simpa using this

theorem continuous_flow (t : ℝ) : Continuous (flow hV t) := by
  obtain ⟨K, hK⟩ := hV.exists_lipschitz
  refine continuous_iff_continuousAt.mpr fun p => Metric.continuousAt_iff.mpr fun ε hε => ?_
  refine ⟨ε / Real.exp (K * |t|), by positivity, fun q hq => ?_⟩
  calc dist (flow hV t q) (flow hV t p) ≤ dist q p * Real.exp (K * |t|) := dist_flow_le hV hK _ _ _
    _ < ε / Real.exp (K * |t|) * Real.exp (K * |t|) := by gcongr
    _ = ε := div_mul_cancel₀ _ (by positivity)

/-! ## Conserved and growing quantities -/

/-- A function with `dU(V) = 1` grows at unit rate along the flow. -/
theorem add_of_fderiv_eq_one {U : P → ℝ} {ω : P → P →L[ℝ] ℝ} (hU : ∀ p, HasFDerivAt U (ω p) p)
    (h1 : ∀ p, ω p (V p) = 1) (p : P) (t : ℝ) : U (flow hV t p) = U p + t := by
  have hd : ∀ s, HasDerivAt (fun s => U (flow hV s p) - s) 0 s := fun s => by
    have h := ((hU _).comp_hasDerivAt s (hasDerivAt_flow hV p s)).sub (hasDerivAt_id s)
    rw [h1, sub_self] at h
    exact h
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simp only [flow_zero, sub_zero] at this
  linarith

/-- A function with `dH(V) = 0` is conserved along the flow. -/
theorem const_of_fderiv_eq_zero {H : P → ℝ} {ω : P → P →L[ℝ] ℝ} (hH : ∀ p, HasFDerivAt H (ω p) p)
    (h0 : ∀ p, ω p (V p) = 0) (p : P) (t : ℝ) : H (flow hV t p) = H p := by
  have hd : ∀ s, HasDerivAt (fun s => H (flow hV s p)) 0 s := fun s => by
    have h := (hH _).comp_hasDerivAt s (hasDerivAt_flow hV p s)
    rw [h0] at h
    exact h
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa using this

/-- A primitive of a periodic one-form changes by a constant under a lattice translation. -/
theorem exists_shift_const {U : P → ℝ} {ω : P → P →L[ℝ] ℝ} (hU : ∀ p, HasFDerivAt U (ω p) p)
    (hω : Periodic2 ω) {k : P} (hk : k ∈ latt) : ∃ C, ∀ p, U (p + k) = U p + C := by
  have hd : ∀ p, HasFDerivAt (fun p => U (p + k) - U p) 0 p := fun p => by
    have h1 := (hU (p + k)).comp p ((hasFDerivAt_id p).add_const k)
    have h := h1.sub (hU p)
    rw [hω p k hk] at h
    simp only [ContinuousLinearMap.comp_id] at h
    rw [sub_self] at h
    exact h
  refine ⟨U (0 + k) - U 0, fun p => ?_⟩
  have := is_const_of_fderiv_eq_zero (fun p => (hd p).differentiableAt)
    (fun p => (hd p).fderiv) p 0
  linarith

/-! ## Return sets and the common period -/

/-- The points returning to themselves modulo `ℤ²` after time `s`. -/
def Fix (s : ℝ) : Set P := {p | flow hV s p - p ∈ latt}

theorem isClosed_fix (s : ℝ) : IsClosed (Fix hV s) :=
  isClosed_latt.preimage ((continuous_flow hV s).sub continuous_id)

theorem fix_eq_empty_or_univ {s : ℝ} (ho : IsOpen (Fix hV s)) :
    Fix hV s = ∅ ∨ Fix hV s = univ :=
  isClopen_iff.mp ⟨isClosed_fix hV s, ho⟩

/-- **A common period.** If every return set is open, one point returns after a nonzero time,
and some `U` satisfies `dU(V) = 1`, then the return times of every point are the multiples of
one `A > 0`. -/
theorem common_period {U : P → ℝ} {ω : P → P →L[ℝ] ℝ} (hU : ∀ p, HasFDerivAt U (ω p) p)
    (h1 : ∀ p, ω p (V p) = 1) (hopen : ∀ s, IsOpen (Fix hV s)) {p₀ : P} {s₀ : ℝ}
    (hs₀ : s₀ ≠ 0) (hp₀ : p₀ ∈ Fix hV s₀) :
    ∃ A > 0, ∀ s p, p ∈ Fix hV s ↔ ∃ n : ℤ, s = n * A := by
  have huniv : ∀ s p, p ∈ Fix hV s → Fix hV s = univ := fun s p hp =>
    (fix_eq_empty_or_univ hV (hopen s)).resolve_left (Set.ne_empty_iff_nonempty.mpr ⟨p, hp⟩)
  let S : AddSubgroup ℝ :=
    { carrier := {s | Fix hV s = univ}
      zero_mem' := by
        refine eq_univ_of_forall fun p => ?_
        simp [Fix, zero_mem_latt]
      add_mem' := by
        intro s t hs ht
        refine eq_univ_of_forall fun p => ?_
        have h1 : flow hV s p - p ∈ latt := (Set.eq_univ_iff_forall.mp hs) p
        have h2 : flow hV t p - p ∈ latt := (Set.eq_univ_iff_forall.mp ht) p
        change flow hV (s + t) p - p ∈ latt
        rw [flow_add]
        have e : flow hV s p = p + (flow hV s p - p) := by abel
        rw [e, flow_add_latt hV t p h1]
        have : flow hV t p + (flow hV s p - p) - p = (flow hV t p - p) + (flow hV s p - p) := by
          abel
        rw [this]
        exact add_mem_latt h2 h1
      neg_mem' := by
        intro s hs
        refine eq_univ_of_forall fun p => ?_
        have h1 : flow hV s (flow hV (-s) p) - flow hV (-s) p ∈ latt :=
          (Set.eq_univ_iff_forall.mp hs) _
        rw [flow_flow_neg] at h1
        change flow hV (-s) p - p ∈ latt
        have := neg_mem_latt h1
        rwa [neg_sub] at this }
  have hmemS : ∀ s, s ∈ S ↔ Fix hV s = univ := fun s => Iff.rfl
  obtain ⟨M, hM0, hM⟩ := hV.exists_bound
  -- `0` is isolated in `S`
  have hiso : Disjoint (S : Set ℝ) (Ioo 0 (1 / (M + 1))) := by
    rw [Set.disjoint_left]
    intro s hs hs'
    have hfix : flow hV s 0 - 0 ∈ latt := (Set.eq_univ_iff_forall.mp hs) 0
    have hnorm : ‖flow hV s 0 - 0‖ < 1 := by
      have := norm_flow_sub_le hV hM 0 0 s
      rw [flow_zero, sub_zero, sub_zero, abs_of_pos hs'.1] at this
      rw [sub_zero]
      have hM1 : 0 < M + 1 := by linarith
      have h2 : s * (M + 1) < 1 := by
        have := hs'.2
        rwa [lt_div_iff₀ hM1] at this
      calc ‖flow hV s 0‖ ≤ M * s := this
        _ < 1 := by nlinarith [hs'.1]
    have h0 : flow hV s 0 = 0 := by
      have := latt_eq_zero hfix hnorm
      rwa [sub_zero] at this
    have := add_of_fderiv_eq_one hV hU h1 0 s
    rw [h0] at this
    linarith [hs'.1]
  have hcyc : IsAddCyclic S := AddSubgroup.isAddCyclic_of_disjoint_Ioo_zero
    (by have : (0 : ℝ) < M + 1 := by linarith
        positivity) hiso
  obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq S).mp hcyc
  have hs₀S : s₀ ∈ S := huniv s₀ p₀ hp₀
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [← hg, AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.mem_bot] at hs₀S
    exact hs₀ hs₀S
  refine ⟨|g|, abs_pos.mpr hg0, fun s p => ?_⟩
  have key : p ∈ Fix hV s ↔ s ∈ S := ⟨fun hp => huniv s p hp, fun hs => by
    rw [(hmemS s).mp hs]; trivial⟩
  rw [key, ← hg, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, rfl⟩
    rcases le_or_gt 0 g with h | h
    · exact ⟨n, by rw [abs_of_nonneg h, zsmul_eq_mul]⟩
    · exact ⟨-n, by rw [abs_of_neg h, zsmul_eq_mul]; push_cast; ring⟩
  · rintro ⟨n, rfl⟩
    rcases le_or_gt 0 g with h | h
    · exact ⟨n, by rw [abs_of_nonneg h, zsmul_eq_mul]⟩
    · exact ⟨-n, by rw [abs_of_neg h, zsmul_eq_mul]; push_cast; ring⟩

end PlasmaLean.Fields.TorusFlow
