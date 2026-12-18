/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.ExteriorOrbitPeriod

/-!
# Every field line on a magnetic torus is closed (Theorem 1.2, first part, in space)

`ExteriorOrbitPeriod` proves closure in the parameter plane for the field `X = B/|B|²`. Here
the result is carried to the field lines of `B` itself in `ℝ³`:

* `curve_unique`: integral curves of a `C¹` field on an open set are unique;
* `reparam`: a time change turns a periodic integral curve of `w • Y` (with `w` periodic and
  bounded below by a positive constant) into a periodic integral curve of `Y`;
* `closed_field_lines`: on a magnetic torus with a rotation symmetry, every `B`-line through a
  point of the torus is a closed curve on the torus, with exact period set `τ ℤ`, and all lines
  wind once around the same nonzero lattice class `k` in the parameter plane.
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace NNReal

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.MagTorus

open TorusFlow

/-- **Uniqueness of integral curves** of a `C¹` field on an open set. -/
theorem curve_unique {Y : Space → Space} {O : Set Space} (hO : IsOpen O)
    (hY : ContDiffOn ℝ 1 Y O) {f g : ℝ → Space} (hf : ∀ t, HasDerivAt f (Y (f t)) t ∧ f t ∈ O)
    (hg : ∀ t, HasDerivAt g (Y (g t)) t ∧ g t ∈ O) {t₀ : ℝ} (h0 : f t₀ = g t₀) : f = g := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).1.continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).1.continuousAt
  have hS : IsClopen {t | f t = g t} := by
    refine ⟨isClosed_eq hfc hgc, isOpen_iff_mem_nhds.mpr fun t ht => ?_⟩
    have hYx : ContDiffAt ℝ 1 Y (f t) := hY.contDiffAt (hO.mem_nhds (hf t).2)
    obtain ⟨K, s, hs, hL⟩ := hYx.exists_lipschitzOnWith
    have hgs : s ∈ 𝓝 (g t) := by rw [← show f t = g t from ht]; exact hs
    have h := ODE_solution_unique_of_eventually (v := fun _ => Y) (s := fun _ => s)
      (Eventually.of_forall fun _ => hL)
      (Filter.Eventually.mono (hfc.continuousAt.preimage_mem_nhds hs)
        fun u hu => ⟨(hf u).1, hu⟩)
      (Filter.Eventually.mono (hgc.continuousAt.preimage_mem_nhds hgs)
        fun u hu => ⟨(hg u).1, hu⟩) ht
    exact h
  have := hS.eq_univ ⟨t₀, h0⟩
  funext t
  exact (Set.eq_univ_iff_forall.mp this t :)

/-- **Time change.** A periodic integral curve of `w • Y`, with `w` continuous, periodic and
bounded below by `m > 0`, becomes after the change of time `θ` an integral curve of `Y` with a
positive period `τ`, and `θ` carries `τ ℤ` exactly onto `A ℤ`. -/
theorem reparam {γ : ℝ → Space} {Y : Space → Space} {w : ℝ → ℝ} {A m : ℝ} (hA : 0 < A)
    (hm : 0 < m) (hw : Continuous w) (hwm : ∀ t, m ≤ w t) (hwA : Function.Periodic w A)
    (hγ : ∀ t, HasDerivAt γ (w t • Y (γ t)) t) :
    ∃ τ > 0, ∃ θ : ℝ ≃o ℝ, θ 0 = 0 ∧ (∀ u, θ (u + τ) = θ u + A) ∧
      (∀ u (n : ℤ), θ u = n * A ↔ u = n * τ) ∧ ∀ u, HasDerivAt (fun u => γ (θ u)) (Y (γ (θ u))) u
    := by
  set T : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, w s
  have hT' : ∀ t, HasDerivAt T (w t) t := fun t => (hw.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hwpos : ∀ t, 0 < w t := fun t => hm.trans_le (hwm t)
  have hmono : StrictMono T := strictMono_of_hasDerivAt_pos hT' hwpos
  have hT0 : T 0 = 0 := intervalIntegral.integral_same
  have hlin : Monotone fun t => T t - m * t := monotone_of_hasDerivAt_nonneg
    (fun t => (hT' t).sub ((hasDerivAt_id t).const_mul m)) fun t => by
      simp only [Pi.zero_apply, mul_one]; linarith [hwm t]
  have hup : ∀ t, 0 ≤ t → m * t ≤ T t := fun t ht => by
    have := hlin ht; simp only [hT0, mul_zero, sub_zero] at this; linarith
  have hdn : ∀ t, t ≤ 0 → T t ≤ m * t := fun t ht => by
    have := hlin ht; simp only [hT0, mul_zero, sub_zero] at this; linarith
  have hsurj : Function.Surjective T := by
    refine (continuous_iff_continuousAt.2 fun t => (hT' t).continuousAt).surjective ?_ ?_
    · exact tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono hup)
        (tendsto_id.const_mul_atTop hm)
    · exact tendsto_atBot_mono' _ ((eventually_le_atBot 0).mono hdn)
        (tendsto_id.const_mul_atBot hm)
  have hshift : ∀ t, T (t + A) = T t + T A := by
    have hc : ∀ t, HasDerivAt (fun t => T (t + A) - T t) 0 t := fun t => by
      have h := ((hT' (t + A)).comp t ((hasDerivAt_id t).add_const A)).sub (hT' t)
      simp only [mul_one, hwA t, sub_self] at h
      exact h
    intro t
    have := is_const_of_deriv_eq_zero (fun t => (hc t).differentiableAt) (fun t => (hc t).deriv)
      t 0
    simp only [zero_add, hT0, sub_zero] at this
    linarith
  set e := StrictMono.orderIsoOfSurjective T hmono hsurj
  have he : ∀ t, e t = T t := fun _ => rfl
  set τ := T A
  have hτ : 0 < τ := by have := hup A hA.le; nlinarith
  have hθ0 : e.symm 0 = 0 := by rw [OrderIso.symm_apply_eq, he, hT0]
  have hθs : ∀ u, e.symm (u + τ) = e.symm u + A := fun u => by
    rw [OrderIso.symm_apply_eq, he, hshift, ← he, OrderIso.apply_symm_apply]
  refine ⟨τ, hτ, e.symm, hθ0, hθs, fun u n => ?_, fun u => ?_⟩
  · have hper : Function.Periodic (fun u => e.symm u - u * (A / τ)) τ := fun u => by
      simp only [hθs]; field_simp; ring
    have hn : e.symm (n * τ) = n * A := by
      have := hper.int_mul_eq n
      simp only [hθ0, zero_mul, sub_zero] at this
      rw [sub_eq_zero] at this; rw [this]; field_simp
    rw [← hn, e.symm.injective.eq_iff]
  · have hθ : HasDerivAt e.symm (w (e.symm u))⁻¹ u :=
      HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hT' _)
        (hwpos _).ne' (Eventually.of_forall fun y => e.apply_symm_apply y)
    have h := (hγ (e.symm u)).scomp u hθ
    rw [smul_smul, inv_mul_cancel₀ (hwpos _).ne', one_smul] at h
    exact h

variable {D : Set Space} {B : Space → Space} {F : P → Space} {a c : Space}

/-- **One closed line from the common period.** Given the common period `A` and the class `k`
of the lines, the line through `F p` closes with period `τ`, advancing by `k` in the parameter
plane. -/
theorem field_line_of_period (hT : MagneticTorus D B F) (hR : RotationSymmetry D B a c) {A : ℝ}
    (hA : 0 < A) (hfix : ∀ s p, p ∈ Fix (hT.pField hR.vac) s ↔ ∃ n : ℤ, s = n * A) {k : P}
    (hk : k ∈ latt) (hkA : ∀ p, flow (hT.pField hR.vac) A p = p + k) (p : P) :
    ∃ τ > 0, ∃ δ : ℝ → Space, δ 0 = F p ∧ (∀ u, HasDerivAt δ (B (δ u)) u) ∧
      (∀ u, δ u ∈ range F) ∧ Function.Periodic δ τ ∧
      (∀ u, δ u = δ 0 ↔ ∃ n : ℤ, u = n * τ) ∧
      (∃ L : ℝ → P, Continuous L ∧ L 0 = 0 ∧ (∀ u, δ u = F (p + L u)) ∧
        ∀ u, L (u + τ) = L u + k) ∧
      ∀ γ : ℝ → Space, γ 0 = F p → (∀ u, HasDerivAt γ (B (γ u)) u ∧ γ u ∈ D) → γ = δ := by
  set hV := hT.pField hR.vac
  set γ : ℝ → Space := fun t => F (flow hV t p)
  set w : ℝ → ℝ := fun t => (‖B (γ t)‖ ^ 2)⁻¹
  have hγA : Function.Periodic γ A := fun t => by
    simp only [γ]
    rw [add_comm t A, flow_add, hkA, flow_add_latt hV t p hk]
    exact hT.periodic _ k hk
  have hwA : Function.Periodic w A := fun t => by simp only [w, hγA t]
  obtain ⟨Mb, hMb, hMbB⟩ := hT.exists_bound_B hR.vac
  have hwm : ∀ t, (Mb ^ 2)⁻¹ ≤ w t := fun t =>
    inv_anti₀ (hT.norm_sq_pos _) (pow_le_pow_left₀ (norm_nonneg _) (hMbB _) 2)
  have hγ' : ∀ t, HasDerivAt γ (w t • B (γ t)) t := fun t => hT.hasDerivAt_line hV p t
  obtain ⟨τ, hτ, θ, hθ0, hθs, hθn, hδ⟩ := reparam hA (by positivity)
    (hT.continuous_inv_normsq hR hV p) hwm hwA hγ'
  have hδ0 : γ (θ 0) = F p := by simp only [γ, hθ0, flow_zero]
  refine ⟨τ, hτ, fun u => γ (θ u), hδ0, hδ, fun u => ⟨_, rfl⟩, fun u => ?_, fun u => ?_,
    ⟨fun u => flow hV (θ u) p - p, ?_, ?_, fun u => ?_, fun u => ?_⟩, ?_⟩
  · simp only [hθs, hγA (θ u)]
  · change γ (θ u) = γ (θ 0) ↔ _
    rw [hδ0]
    constructor
    · intro h
      have hmem : p ∈ Fix hV (θ u) := hT.inj p _ h.symm
      obtain ⟨n, hn⟩ := (hfix (θ u) p).1 hmem
      exact ⟨n, (hθn u n).1 hn⟩
    · rintro ⟨n, hn⟩
      have hmem : p ∈ Fix hV (θ u) := (hfix (θ u) p).2 ⟨n, (hθn u n).2 hn⟩
      have := hT.periodic p _ hmem
      simp only [γ]
      rw [← this, add_sub_cancel]
  · exact ((continuous_flow_time hV p).comp θ.continuous).sub continuous_const
  · simp only [hθ0, flow_zero, sub_self]
  · simp only [γ, add_sub_cancel]
  · simp only [hθs, flow_add, hkA]
    abel
  · intro g hg0 hg
    exact curve_unique hR.vac.isOpen (hR.vac.contDiffOn.of_le (by norm_num)) hg
      (fun u => ⟨hδ u, hT.mem _⟩) (t₀ := 0) (by rw [hg0, hδ0])


/-- **Theorem 1.2, first part: every field line is closed.** Let `T` be a magnetic torus,
parametrized by `F`, in a vacuum region `D` carrying a rotation symmetry. Then there are a
time `A > 0` and a nonzero lattice vector `k` with `flow A p = p + k` for every parameter `p`
(all lines have the same class `k`). Through each point `F p` there is a field line `δ` of
`B` lying on the torus that is periodic with exact period set `τ ℤ`, `τ > 0`, and every
integral curve of `B` in `D` through `F p` equals `δ`. The line lifts to the parameter plane
as `u ↦ p + L u` with `L (u + τ) = L u + k`: after one period it has gone once around the
common class `k`. -/
theorem closed_field_lines (hT : MagneticTorus D B F) (hR : RotationSymmetry D B a c) :
    ∃ A > 0, ∃ k ∈ latt, k ≠ 0 ∧ (∀ p, flow (hT.pField hR.vac) A p = p + k) ∧
      ∀ p, ∃ τ > 0, ∃ δ : ℝ → Space, δ 0 = F p ∧ (∀ u, HasDerivAt δ (B (δ u)) u) ∧
        (∀ u, δ u ∈ range F) ∧ Function.Periodic δ τ ∧
        (∀ u, δ u = δ 0 ↔ ∃ n : ℤ, u = n * τ) ∧
        (∃ L : ℝ → P, Continuous L ∧ L 0 = 0 ∧ (∀ u, δ u = F (p + L u)) ∧
          ∀ u, L (u + τ) = L u + k) ∧
        ∀ γ : ℝ → Space, γ 0 = F p → (∀ u, HasDerivAt γ (B (γ u)) u ∧ γ u ∈ D) → γ = δ := by
  set hV := hT.pField hR.vac
  obtain ⟨A, hA, hfix⟩ := hT.common_period_torus hR hV
  have hall : ∀ p, p ∈ Fix hV A := fun p => (hfix A p).2 ⟨1, by simp⟩
  obtain ⟨k, hk, hk0, hkA⟩ := hT.orbit_class hR hV hA hall
  exact ⟨A, hA, k, hk, hk0, hkA, field_line_of_period hT hR hA hfix hk hkA⟩

end PlasmaLean.Fields.MagTorus
