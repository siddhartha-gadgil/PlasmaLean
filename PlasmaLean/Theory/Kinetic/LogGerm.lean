/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Analytic-plus-logarithm germs (Q-37(b), claim 36, N-220)

Source: "Proofs for PlasmaLean" (15 December 2026), Q-37(b), "Analytic continuation at
nondegenerate critical heights", p. 19. Near a nondegenerate critical height `c`, the action is
`J(c + t) = U(t) + V(t) log |t|` with `U`, `V` analytic at `0`, the same germs on both sides.

* `logGerm_eq_zero`: if `U(t) + V(t) log t = 0` for small `t > 0`, then `U` and `V` vanish near
  `0`.
* `HasLogGerm`: `f` has an analytic-plus-log germ at `c`; closed under `sub`, `add`,
  `const_mul`, `comp_sub` (shift) and `congr` (local equality); `HasLogGerm.of_analyticAt`.
* `HasLogGerm.eventuallyEq_left`: **two such functions that agree just above `c` agree just below
  `c`.** This is the step that carries an equality of actions down through a critical height.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Real

namespace PlasmaLean.Kinetic.LogGerm

/-- An analytic function vanishing on a right neighbourhood of `0` vanishes near `0`. -/
theorem eventually_zero_of_right {U : ℝ → ℝ} (hU : AnalyticAt ℝ U 0)
    (h : ∀ᶠ t in 𝓝[>] 0, U t = 0) : ∀ᶠ t in 𝓝 0, U t = 0 :=
  hU.frequently_zero_iff_eventually_zero.mp
    (h.frequently.filter_mono (nhdsWithin_mono _ fun _ (ht : 0 < _) => ht.ne'))

private theorem tendsto_W {W : ℝ → ℝ} (hW : AnalyticAt ℝ W 0) :
    Tendsto W (𝓝[>] 0) (𝓝 (W 0)) :=
  hW.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- `W(t) log t` has no finite limit as `t → 0⁺` when `W(0) ≠ 0`. -/
private theorem not_tendsto_mul_log {W : ℝ → ℝ} (hW : AnalyticAt ℝ W 0) (hW0 : W 0 ≠ 0)
    (a : ℝ) : ¬Tendsto (fun t => W t * log t) (𝓝[>] 0) (𝓝 a) := by
  intro hlim
  rcases lt_or_gt_of_ne hW0 with hneg | hpos
  · exact not_tendsto_nhds_of_tendsto_atTop
      ((tendsto_W hW).neg_mul_atBot hneg tendsto_log_nhdsGT_zero) a hlim
  · exact not_tendsto_nhds_of_tendsto_atBot
      ((tendsto_W hW).pos_mul_atBot hpos tendsto_log_nhdsGT_zero) a hlim

/-- **Uniqueness of analytic-plus-log germs.** If `U(t) + V(t) log t = 0` for small `t > 0`,
with `U`, `V` analytic at `0`, then both vanish near `0`. -/
theorem logGerm_eq_zero {U V : ℝ → ℝ} (hU : AnalyticAt ℝ U 0) (hV : AnalyticAt ℝ V 0)
    (h : ∀ᶠ t in 𝓝[>] 0, U t + V t * log t = 0) :
    (∀ᶠ t in 𝓝 0, U t = 0) ∧ ∀ᶠ t in 𝓝 0, V t = 0 := by
  have hVz : ∀ᶠ t in 𝓝 0, V t = 0 := by
    by_contra hne
    obtain ⟨n, W, hWa, hW0, hVeq⟩ := hV.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hne
    have hrel : ∀ᶠ t in 𝓝[>] (0 : ℝ), U t = -(t ^ n * (W t * log t)) := by
      filter_upwards [h, hVeq.filter_mono nhdsWithin_le_nhds] with t h1 h2
      rw [h2, sub_zero, smul_eq_mul] at h1
      linarith
    by_cases hUz : ∀ᶠ t in 𝓝 0, U t = 0
    · have hWz : ∀ᶠ t in 𝓝[>] (0 : ℝ), W t = 0 := by
        filter_upwards [hrel, hUz.filter_mono nhdsWithin_le_nhds,
          Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t h1 h2 h3
        rw [h2] at h1
        have hl : log t ≠ 0 := (Real.log_neg h3.1 h3.2).ne
        have hp : t ^ n ≠ 0 := pow_ne_zero _ h3.1.ne'
        have h0 : t ^ n * (W t * log t) = 0 := by linarith
        rcases mul_eq_zero.mp h0 with h4 | h4
        · exact absurd h4 hp
        · rcases mul_eq_zero.mp h4 with h5 | h5
          · exact h5
          · exact absurd h5 hl
      exact hW0 (tendsto_nhds_unique (tendsto_W hWa)
        (tendsto_const_nhds.congr' (hWz.mono fun t ht => ht.symm)))
    · obtain ⟨j, U₁, hU₁a, hU₁0, hUeq⟩ := hU.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hUz
      have hrel2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ j * U₁ t = -(t ^ n * (W t * log t)) := by
        filter_upwards [hrel, hUeq.filter_mono nhdsWithin_le_nhds] with t h1 h2
        rw [← h1, h2, sub_zero, smul_eq_mul]
      rcases le_or_gt j n with hjn | hjn
      · have hrel3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), U₁ t = -(t ^ (n - j) * (W t * log t)) := by
          filter_upwards [hrel2, self_mem_nhdsWithin] with t h1 (h2 : 0 < t)
          have hp : t ^ j ≠ 0 := pow_ne_zero _ h2.ne'
          have e : t ^ n = t ^ j * t ^ (n - j) := by rw [← pow_add, Nat.add_sub_cancel' hjn]
          rw [e] at h1
          apply mul_left_cancel₀ hp
          rw [h1]; ring
        rcases Nat.eq_or_lt_of_le hjn with heq | hlt
        · apply not_tendsto_mul_log hWa hW0 (-U₁ 0)
          refine (tendsto_W hU₁a).neg.congr' ?_
          filter_upwards [hrel3] with t ht
          rw [ht, ← heq, Nat.sub_self, pow_zero]; ring
        · have hk : 0 < n - j := Nat.sub_pos_of_lt hlt
          have hlim : Tendsto (fun t => -(t ^ (n - j) * (W t * log t))) (𝓝[>] 0) (𝓝 0) := by
            have h1 := (tendsto_log_mul_rpow_nhdsGT_zero (r := ((n - j : ℕ) : ℝ))
              (by exact_mod_cast hk)).mul (tendsto_W hWa)
            rw [zero_mul] at h1
            have h2 := h1.neg
            rw [neg_zero] at h2
            refine h2.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
            rw [Real.rpow_natCast]; ring
          exact hU₁0 (tendsto_nhds_unique (tendsto_W hU₁a)
            (hlim.congr' (hrel3.mono fun t ht => ht.symm)))
      · apply not_tendsto_mul_log hWa hW0 0
        have hk : 0 < j - n := Nat.sub_pos_of_lt hjn
        have h1 : Tendsto (fun t : ℝ => -(t ^ (j - n) * U₁ t)) (𝓝[>] 0) (𝓝 0) := by
          have h2 := (((continuous_pow (j - n)).tendsto (0 : ℝ)).mono_left
            nhdsWithin_le_nhds).mul (tendsto_W hU₁a)
          rw [zero_pow hk.ne', zero_mul] at h2
          simpa using h2.neg
        refine h1.congr' ?_
        filter_upwards [hrel2, self_mem_nhdsWithin] with t h3 (h4 : 0 < t)
        have hp : t ^ n ≠ 0 := pow_ne_zero _ h4.ne'
        have e : t ^ j = t ^ n * t ^ (j - n) := by
          rw [← pow_add, Nat.add_sub_cancel' hjn.le]
        rw [e] at h3
        apply mul_left_cancel₀ hp
        linear_combination (-1 : ℝ) * h3
  refine ⟨eventually_zero_of_right hU ?_, hVz⟩
  filter_upwards [h, hVz.filter_mono nhdsWithin_le_nhds] with t h1 h2
  rw [h2, zero_mul, add_zero] at h1
  exact h1

/-- `f` has an analytic-plus-log germ at `c`: `f(c + t) = U(t) + V(t) log |t|` for small
`t ≠ 0`, with `U`, `V` analytic at `0`. -/
def HasLogGerm (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ U V : ℝ → ℝ, AnalyticAt ℝ U 0 ∧ AnalyticAt ℝ V 0 ∧
    ∀ᶠ t in 𝓝[≠] 0, f (c + t) = U t + V t * log |t|

theorem HasLogGerm.sub {f g : ℝ → ℝ} {c : ℝ} (hf : HasLogGerm f c) (hg : HasLogGerm g c) :
    HasLogGerm (fun h => f h - g h) c := by
  obtain ⟨U₁, V₁, hU₁, hV₁, h₁⟩ := hf
  obtain ⟨U₂, V₂, hU₂, hV₂, h₂⟩ := hg
  refine ⟨fun t => U₁ t - U₂ t, fun t => V₁ t - V₂ t, hU₁.sub hU₂, hV₁.sub hV₂, ?_⟩
  filter_upwards [h₁, h₂] with t e₁ e₂
  rw [e₁, e₂]; ring

/-- An analytic function has an analytic-plus-log germ (with `V = 0`). -/
theorem HasLogGerm.of_analyticAt {f : ℝ → ℝ} {c : ℝ} (hf : AnalyticAt ℝ f c) :
    HasLogGerm f c := by
  refine ⟨fun t => f (c + t), fun _ => 0, ?_, analyticAt_const, ?_⟩
  · exact (by simpa using hf : AnalyticAt ℝ f (c + 0)).comp
      ((analyticAt_const).add analyticAt_id)
  · exact Eventually.of_forall fun t => by simp

theorem HasLogGerm.add {f g : ℝ → ℝ} {c : ℝ} (hf : HasLogGerm f c) (hg : HasLogGerm g c) :
    HasLogGerm (fun h => f h + g h) c := by
  obtain ⟨U₁, V₁, hU₁, hV₁, h₁⟩ := hf
  obtain ⟨U₂, V₂, hU₂, hV₂, h₂⟩ := hg
  refine ⟨fun t => U₁ t + U₂ t, fun t => V₁ t + V₂ t, hU₁.add hU₂, hV₁.add hV₂, ?_⟩
  filter_upwards [h₁, h₂] with t e₁ e₂
  rw [e₁, e₂]; ring

theorem HasLogGerm.const_mul {f : ℝ → ℝ} {c : ℝ} (a : ℝ) (hf : HasLogGerm f c) :
    HasLogGerm (fun h => a * f h) c := by
  obtain ⟨U, V, hU, hV, h⟩ := hf
  refine ⟨fun t => a * U t, fun t => a * V t, analyticAt_const.mul hU,
    analyticAt_const.mul hV, ?_⟩
  filter_upwards [h] with t e
  rw [e]; ring

/-- Moving a germ at `0` to `c`. -/
theorem HasLogGerm.comp_sub {M : ℝ → ℝ} (hM : HasLogGerm M 0) (c : ℝ) :
    HasLogGerm (fun h => M (h - c)) c := by
  obtain ⟨U, V, hU, hV, h⟩ := hM
  refine ⟨U, V, hU, hV, ?_⟩
  filter_upwards [h] with t e
  rw [zero_add] at e
  rw [add_sub_cancel_left, e]

/-- Germs only depend on the function near `c`. -/
theorem HasLogGerm.congr {f g : ℝ → ℝ} {c : ℝ} (hf : HasLogGerm f c)
    (hfg : ∀ᶠ x in 𝓝 c, f x = g x) : HasLogGerm g c := by
  obtain ⟨U, V, hU, hV, h⟩ := hf
  refine ⟨U, V, hU, hV, ?_⟩
  have ht : Tendsto (fun t : ℝ => c + t) (𝓝 0) (𝓝 (c + 0)) := tendsto_const_nhds.add tendsto_id
  rw [add_zero] at ht
  filter_upwards [h, (ht.eventually hfg).filter_mono nhdsWithin_le_nhds] with t e₁ e₂
  rw [← e₂, e₁]

private theorem tendsto_shift_right (c : ℝ) :
    Tendsto (fun t => c + t) (𝓝[>] 0) (𝓝[>] c) := by
  have h : Tendsto (fun t => c + t) (𝓝 0) (𝓝 c) := by
    have : Tendsto (fun t : ℝ => c + t) (𝓝 0) (𝓝 (c + 0)) := tendsto_const_nhds.add tendsto_id
    rwa [add_zero] at this
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (h.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  change c < c + t
  linarith

private theorem tendsto_unshift_left (c : ℝ) :
    Tendsto (fun h => h - c) (𝓝[<] c) (𝓝[<] 0) := by
  have h : Tendsto (fun h => h - c) (𝓝 c) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t - c) (𝓝 c) (𝓝 (c - c)) := tendsto_id.sub tendsto_const_nhds
    rwa [sub_self] at this
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (h.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < c)
  change t - c < 0
  linarith

/-- **Continuation through a critical height.** Two functions with analytic-plus-log germs at
`c` that agree just above `c` agree just below `c`. -/
theorem HasLogGerm.eventuallyEq_left {f g : ℝ → ℝ} {c : ℝ} (hf : HasLogGerm f c)
    (hg : HasLogGerm g c)
    (h : ∀ᶠ x in 𝓝[>] c, f x = g x) : ∀ᶠ x in 𝓝[<] c, f x = g x := by
  obtain ⟨U, V, hU, hV, hD⟩ := hf.sub hg
  have hright : ∀ᶠ t in 𝓝[>] (0 : ℝ), U t + V t * log t = 0 := by
    filter_upwards [tendsto_shift_right c h, hD.filter_mono (nhdsWithin_mono _
      fun _ ht => ne_of_gt ht), self_mem_nhdsWithin] with t h1 h2 (h3 : 0 < t)
    have h4 := h2
    rw [abs_of_pos h3] at h4
    rw [← h4, h1, sub_self]
  obtain ⟨hU0, hV0⟩ := logGerm_eq_zero hU hV hright
  have hleft : ∀ᶠ t in 𝓝[<] (0 : ℝ), f (c + t) - g (c + t) = 0 := by
    filter_upwards [hD.filter_mono (nhdsWithin_mono _ fun _ ht => ne_of_lt ht),
      hU0.filter_mono nhdsWithin_le_nhds, hV0.filter_mono nhdsWithin_le_nhds] with t h1 h2 h3
    rw [h1, h2, h3]; ring
  filter_upwards [tendsto_unshift_left c hleft] with x hx
  have hx' : f (c + (x - c)) - g (c + (x - c)) = 0 := hx
  rw [add_sub_cancel] at hx'
  linarith

end PlasmaLean.Kinetic.LogGerm
