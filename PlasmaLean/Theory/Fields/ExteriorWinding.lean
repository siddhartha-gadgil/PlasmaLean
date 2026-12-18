/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.ExteriorFieldLines

/-!
# Winding of the closed lines: the rotational transform (Theorem 1.2, second part, partial)

For a curve on a torus with lifted angle coordinates `(P(t), Q(t))` (in turns, starting at
`0`), the manuscript says the line **has transform `ι`** if `|Q(t)| → ∞` and `P(t)/Q(t) → ι`.

* `HasTransform`: the definition, with the divergence of `|Q|` required explicitly, so that
  Lean's `x / 0 = 0` cannot produce a spurious transform `0` (`meridian_no_transform` versus
  `meridian_ratio_tendsto_zero`).
* `hasTransform_iff_of_periodic`: a lift with `L (t + τ) = L t + (p, q)` has a transform iff
  `q ≠ 0`, and then the transform is `p / q`. In particular class `(±1, 0)` has no transform
  and class `(0, ±1)` has transform `0`.
* `hasTransform_shear`: shearing the coordinates by `k` meridians shifts the transform by `k`, so
  the value depends on the choice of basis (the regression test of the handoff brief).
* `winding_of_rotation`: on a magnetic torus with a rotation symmetry, in the parametrization
  coordinates every field line has transform `k.1 / k.2` if `k.2 ≠ 0` and none if `k.2 = 0`,
  where `k` is the common class of `closed_field_lines`, the same for every start.

Not formalized here: that `k` is `±µ` or `±λ` in the homologically preferred basis
(`µ = ker(H₁T → H₁V)`, `λ = ker(H₁T → H₁E)`). This needs primitivity of embedded essential
curves on `T²`, the kernel basis of an embedded solid torus, and the planar Jordan disc theorem.
-/

open Set Filter Topology

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.MagTorus

open TorusFlow

/-- A lifted curve `t ↦ (P t, Q t)` **has transform `ι`**: `|Q| → ∞` and `P / Q → ι`. -/
def HasTransform (L : ℝ → P) (ι : ℝ) : Prop :=
  Tendsto (fun t => |(L t).2|) atTop atTop ∧ Tendsto (fun t => (L t).1 / (L t).2) atTop (𝓝 ι)

/-- A lift that advances by `k` every period `τ` stays within bounded distance of the straight
line `t ↦ (t / τ) • k`. -/
theorem exists_bound_of_periodic {L : ℝ → P} {τ : ℝ} {k : P} (hτ : 0 < τ) (hL : Continuous L)
    (hper : ∀ t, L (t + τ) = L t + k) : ∃ C, ∀ t, ‖L t - (t / τ) • k‖ ≤ C := by
  set g : ℝ → P := fun t => L t - (t / τ) • k
  have hg : Continuous g := hL.sub ((continuous_id.div_const τ).smul continuous_const)
  have hgp : Function.Periodic g τ := fun t => by
    simp only [g, hper, add_div, div_self hτ.ne', add_smul, one_smul]; abel
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := τ)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨C, fun t => ?_⟩
  obtain ⟨y, hy, hyt⟩ := hgp.exists_mem_Ico₀ hτ t
  rw [show L t - (t / τ) • k = g t from rfl, hyt]
  exact hC y (Ico_subset_Icc_self hy)

/-- A lift within bounded distance of `t ↦ (t / τ) • k`, with `k.2 ≠ 0`, has transform
`k.1 / k.2`. -/
theorem hasTransform_of_bound {L : ℝ → P} {τ C : ℝ} {k : P} (hτ : 0 < τ) (hk2 : k.2 ≠ 0)
    (h1 : ∀ t, |(L t).1 - t / τ * k.1| ≤ C) (h2 : ∀ t, |(L t).2 - t / τ * k.2| ≤ C) :
    HasTransform L (k.1 / k.2) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (h1 0)
  have hk : 0 < |k.2| := abs_pos.mpr hk2
  have hQ : Tendsto (fun t => |(L t).2|) atTop atTop := by
    refine tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono fun t ht => ?_)
      (tendsto_atTop_add_const_right _ (-C)
        (tendsto_id.const_mul_atTop (div_pos hk hτ)))
    have e : |t / τ * k.2| = |k.2| / τ * t := by
      rw [abs_mul, abs_of_nonneg (div_nonneg ht hτ.le)]; ring
    have := abs_sub_abs_le_abs_sub (t / τ * k.2) (L t).2
    rw [abs_sub_comm] at this
    simp only [id]
    linarith [h2 t]
  refine ⟨hQ, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set K := C * (|k.1| + |k.2|) / |k.2|
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := K)).div_atTop hQ)
  filter_upwards [hQ.eventually (eventually_gt_atTop 0)] with t ht
  have hQ0 : (L t).2 ≠ 0 := abs_pos.mp ht
  set s := t / τ
  have key : (L t).1 / (L t).2 - k.1 / k.2 =
      (((L t).1 - s * k.1) * k.2 - ((L t).2 - s * k.2) * k.1) / ((L t).2 * k.2) := by
    field_simp; ring
  rw [Real.norm_eq_abs, key, abs_div, abs_mul, div_le_iff₀ (by positivity)]
  have hK : K / |(L t).2| * (|(L t).2| * |k.2|) = C * (|k.1| + |k.2|) := by
    simp only [K]; field_simp
  rw [hK]
  calc |((L t).1 - s * k.1) * k.2 - ((L t).2 - s * k.2) * k.1|
      ≤ |((L t).1 - s * k.1) * k.2| + |((L t).2 - s * k.2) * k.1| := abs_sub _ _
    _ = |(L t).1 - s * k.1| * |k.2| + |(L t).2 - s * k.2| * |k.1| := by
        rw [abs_mul, abs_mul]
    _ ≤ C * |k.2| + C * |k.1| := add_le_add
        (mul_le_mul_of_nonneg_right (h1 t) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (h2 t) (abs_nonneg _))
    _ = C * (|k.1| + |k.2|) := by ring

/-- **The transform of a periodic lift.** If `L (t + τ) = L t + (p, q)` then `L` has a transform
iff `q ≠ 0`, and the transform is `p / q`. -/
theorem hasTransform_iff_of_periodic {L : ℝ → P} {τ : ℝ} {k : P} (hτ : 0 < τ)
    (hL : Continuous L) (hper : ∀ t, L (t + τ) = L t + k) (ι : ℝ) :
    HasTransform L ι ↔ k.2 ≠ 0 ∧ ι = k.1 / k.2 := by
  obtain ⟨C, hC⟩ := exists_bound_of_periodic hτ hL hper
  have h1 : ∀ t, |(L t).1 - t / τ * k.1| ≤ C := fun t =>
    le_trans (le_trans (by simp) (norm_fst_le _)) (hC t)
  have h2 : ∀ t, |(L t).2 - t / τ * k.2| ≤ C := fun t =>
    le_trans (le_trans (by simp) (norm_snd_le _)) (hC t)
  constructor
  · rintro ⟨hQ, hPQ⟩
    have hk2 : k.2 ≠ 0 := by
      intro h0
      obtain ⟨t, ht⟩ := (hQ.eventually (eventually_gt_atTop C)).exists
      have := h2 t
      rw [h0, mul_zero, sub_zero] at this
      linarith
    exact ⟨hk2, tendsto_nhds_unique hPQ (hasTransform_of_bound hτ hk2 h1 h2).2⟩
  · rintro ⟨hk2, rfl⟩
    exact hasTransform_of_bound hτ hk2 h1 h2

/-! ## Regression tests -/

/-- **A meridian has no transform**, although its ratio `P / Q = t / 0 = 0` tends to `0` in
Lean (`meridian_ratio_tendsto_zero`): the condition `|Q| → ∞` is what excludes it. -/
theorem meridian_no_transform (ι : ℝ) : ¬ HasTransform (fun t => ((t, 0) : P)) ι := by
  rw [hasTransform_iff_of_periodic (k := (1, 0)) one_pos (by fun_prop) (fun t => by
    simp only [Prod.mk_add_mk, add_zero]) ι]
  simp

theorem meridian_ratio_tendsto_zero :
    Tendsto (fun t => ((t, 0) : P).1 / ((t, 0) : P).2) atTop (𝓝 0) := by
  simp only [div_zero]; exact tendsto_const_nhds

/-- **A longitude has transform `0`.** -/
theorem longitude_transform : HasTransform (fun t => ((0, t) : P)) 0 := by
  rw [hasTransform_iff_of_periodic (k := (0, 1)) one_pos (by fun_prop) (fun t => by
    simp only [Prod.mk_add_mk, add_zero]) 0]
  simp

/-- The coordinates sheared by `k` meridians: `(P, Q) ↦ (P + k Q, Q)`. -/
def shear (k : ℝ) (L : ℝ → P) (t : ℝ) : P := ((L t).1 + k * (L t).2, (L t).2)

/-- **Shearing shifts the transform.** Changing the longitude by `k` meridians changes the
transform from `ι` to `ι + k`, so its value depends on the preferred basis. -/
theorem hasTransform_shear {L : ℝ → P} {ι : ℝ} (k : ℝ) (h : HasTransform L ι) :
    HasTransform (shear k L) (ι + k) := by
  refine ⟨h.1, (h.2.add_const k).congr' ?_⟩
  filter_upwards [h.1.eventually (eventually_gt_atTop 0)] with t ht
  have hQ0 : (L t).2 ≠ 0 := abs_pos.mp ht
  simp only [shear]
  rw [add_div, mul_div_assoc, div_self hQ0, mul_one]

/-- The sheared longitude has transform `k`, not `0`. -/
example (k : ℝ) : HasTransform (shear k fun t => ((0, t) : P)) k := by
  simpa using hasTransform_shear k longitude_transform

/-! ## The transform of the closed lines -/

variable {D : Set Space} {B : Space → Space} {F : P → Space} {a c : Space}

/-- **Theorem 1.2, winding in parameter coordinates.** On a magnetic torus with a rotation
symmetry there is one nonzero lattice class `k` such that every field line, lifted to the
parameter plane from its starting point, has transform `k.1 / k.2` if `k.2 ≠ 0` and no
transform if `k.2 = 0`. -/
theorem winding_of_rotation (hT : MagneticTorus D B F) (hR : RotationSymmetry D B a c) :
    ∃ k ∈ latt, k ≠ 0 ∧ ∀ p, ∃ δ : ℝ → Space, δ 0 = F p ∧ (∀ u, HasDerivAt δ (B (δ u)) u) ∧
      (∀ γ : ℝ → Space, γ 0 = F p → (∀ u, HasDerivAt γ (B (γ u)) u ∧ γ u ∈ D) → γ = δ) ∧
      ∃ L : ℝ → P, Continuous L ∧ L 0 = 0 ∧ (∀ u, δ u = F (p + L u)) ∧
        ∀ ι, HasTransform L ι ↔ k.2 ≠ 0 ∧ ι = k.1 / k.2 := by
  obtain ⟨A, -, k, hk, hk0, -, hline⟩ := closed_field_lines hT hR
  refine ⟨k, hk, hk0, fun p => ?_⟩
  obtain ⟨τ, hτ, δ, hδ0, hδ, -, -, -, ⟨L, hL, hL0, hδL, hLτ⟩, huniq⟩ := hline p
  exact ⟨δ, hδ0, hδ, huniq, L, hL, hL0, hδL, hasTransform_iff_of_periodic hτ hL hLτ⟩

/-- **The conclusion of Theorem 1.2 in parameter coordinates**, as one predicate: there is a
nonzero lattice class `k` such that through every point `F p` the field line `δ` of `B` is
closed with exact period set `τ ℤ`, is the only integral curve of `B` in `D` through `F p`,
lifts to `u ↦ p + L u` with `L (u + τ) = L u + k`, and has transform `k.1 / k.2` if `k.2 ≠ 0`
and none if `k.2 = 0`. -/
def ClosedWinding (D : Set Space) (B : Space → Space) (F : P → Space) : Prop :=
  ∃ k ∈ latt, k ≠ 0 ∧ ∀ p, ∃ τ > 0, ∃ δ : ℝ → Space, δ 0 = F p ∧
    (∀ u, HasDerivAt δ (B (δ u)) u) ∧ Function.Periodic δ τ ∧
    (∀ u, δ u = δ 0 ↔ ∃ n : ℤ, u = n * τ) ∧
    (∀ γ : ℝ → Space, γ 0 = F p → (∀ u, HasDerivAt γ (B (γ u)) u ∧ γ u ∈ D) → γ = δ) ∧
    ∃ L : ℝ → P, Continuous L ∧ L 0 = 0 ∧ (∀ u, δ u = F (p + L u)) ∧
      (∀ u, L (u + τ) = L u + k) ∧ ∀ ι, HasTransform L ι ↔ k.2 ≠ 0 ∧ ι = k.1 / k.2

/-- **Theorem 1.2 (closure and winding in parameter coordinates) from a rotation symmetry.** -/
theorem closedWinding_of_rotation (hT : MagneticTorus D B F) (hR : RotationSymmetry D B a c) :
    ClosedWinding D B F := by
  obtain ⟨A, -, k, hk, hk0, -, hline⟩ := closed_field_lines hT hR
  refine ⟨k, hk, hk0, fun p => ?_⟩
  obtain ⟨τ, hτ, δ, hδ0, hδ, -, hper, hret, ⟨L, hL, hL0, hδL, hLτ⟩, huniq⟩ := hline p
  exact ⟨τ, hτ, δ, hδ0, hδ, hper, hret, huniq, L, hL, hL0, hδL, hLτ,
    hasTransform_iff_of_periodic hτ hL hLτ⟩

/-- A line through a point of the torus that **never returns** rules out every rotation
symmetry. -/
theorem not_rotation_of_never_closes (hT : MagneticTorus D B F) {p : P} {γ : ℝ → Space}
    (hγ0 : γ 0 = F p) (hγ : ∀ u, HasDerivAt γ (B (γ u)) u ∧ γ u ∈ D)
    (hnever : ∀ u ≠ 0, γ u ≠ γ 0) : ¬ RotationSymmetry D B a c := by
  intro hR
  obtain ⟨k, -, -, hline⟩ := closedWinding_of_rotation hT hR
  obtain ⟨τ, hτ, δ, -, -, -, hret, huniq, -⟩ := hline p
  have hγδ := huniq γ hγ0 hγ
  apply hnever τ hτ.ne'
  rw [hγδ]
  exact (hret τ).2 ⟨1, by simp⟩

end PlasmaLean.Fields.MagTorus
