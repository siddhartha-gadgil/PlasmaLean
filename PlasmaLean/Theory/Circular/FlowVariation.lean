/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Tactic.Linarith

/-! # Uniform first variation for a two-sided trajectory segment -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.FlowVariation
open Set Filter Real
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {K T : ℝ}

private theorem forward {e : ℝ} {f df : ℝ → E}
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (df t) t)
    (h0 : f 0 = 0)
    (hb : ∀ t ∈ Icc 0 T, ‖df t‖ ≤ K * ‖f t‖ + e)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖f t‖ ≤ gronwallBound 0 K e t := by
  simpa only [sub_zero] using norm_le_gronwallBound_of_norm_deriv_right_le
    (f := f) (f' := df) (a := 0) (b := T) (δ := 0)
    (fun z hz => (hf z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hf z (Ico_subset_Icc_self hz)).hasDerivWithinAt)
    (by simp [h0]) (fun z hz => hb z (Ico_subset_Icc_self hz)) t ht

/-- Forward and backward Grönwall estimates with the same uniform budget. -/
theorem two_sided {e : ℝ} {f df : ℝ → E} (hK : 0 ≤ K) (he : 0 ≤ e)
    (hf : ∀ t ∈ Icc (-T) T, HasDerivAt f (df t) t)
    (h0 : f 0 = 0)
    (hb : ∀ t ∈ Icc (-T) T, ‖df t‖ ≤ K * ‖f t‖ + e)
    (t : ℝ) (ht : t ∈ Icc (-T) T) :
    ‖f t‖ ≤ gronwallBound 0 K e T := by
  have hp : Icc (0:ℝ) T ⊆ Icc (-T) T := Icc_subset_Icc_left (by linarith [ht.1,ht.2])
  have hm : ∀ z ∈ Icc 0 T, -z ∈ Icc (-T) T := by
    intro z hz
    constructor <;> linarith [hz.1,hz.2]
  rcases le_total 0 t with hs | hs
  · exact (forward (fun z hz => hf z (hp hz)) h0 (fun z hz => hb z (hp hz))
      t ⟨hs,ht.2⟩).trans (gronwallBound_mono le_rfl he hK ht.2)
  · have hneg : ∀ z ∈ Icc 0 T, HasDerivAt (fun y => f (-y)) (-df (-z)) z := by
      intro z hz
      simpa [Function.comp_def] using (hf (-z) (hm z hz)).scomp z (hasDerivAt_id' z).neg
    have hnt : -t ∈ Icc 0 T := ⟨by linarith,by linarith [ht.1]⟩
    have h := forward (df := fun z => -df (-z)) hneg (by simpa using h0)
      (fun z hz => by simpa only [norm_neg] using hb (-z) (hm z hz)) (-t) hnt
    simpa using h.trans (gronwallBound_mono le_rfl he hK hnt.2)

variable {R R' : ℝ → E} {X : ℝ → ℝ → E} {F : ℝ → E → E}

/-- Little-oh control of the solution error uniformly over the entire
interval. Lipschitz control is required only along the compared states. -/
theorem uniform (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hr : ∀ t ∈ Icc (-T) T, HasDerivAt R (R' t) t)
    (hs : ∀ᶠ ε : ℝ in 𝓝 0, X ε 0 = ε • R 0 ∧ ∀ t ∈ Icc (-T) T,
      HasDerivAt (X ε) (F t (X ε t)) t ∧
      ‖F t (X ε t) - F t (ε • R t)‖ ≤ K * ‖X ε t - ε • R t‖)
    (hd : ∀ η : ℝ, 0 < η → ∀ᶠ ε : ℝ in 𝓝 0, ∀ t ∈ Icc (-T) T,
      ‖F t (ε • R t) - ε • R' t‖ ≤ η * ‖ε‖)
    (c : ℝ) (hc : 0 < c) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ t ∈ Icc (-T) T, ‖X ε t - ε • R t‖ ≤ c * ‖ε‖ := by
  let M := gronwallBound 0 K 1 T
  have hm : 0 ≤ M := by
    unfold M
    have he := gronwallBound_mono (δ := 0) (ε := 1) le_rfl zero_le_one hK hT
    simpa only [gronwallBound_x0] using he
  let η := c / (M+1)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [hs,hd η hη] with ε hx he
  intro t ht
  have hn := norm_nonneg ε
  have hh := two_sided (f := fun z => X ε z - ε • R z)
    (df := fun z => F z (X ε z) - ε • R' z) hK (mul_nonneg hη.le hn)
    (fun z hz => (hx.2 z hz).1.sub ((hr z hz).const_smul ε))
    (by simp [hx.1])
    (fun z hz => (norm_sub_le_norm_sub_add_norm_sub _ (F z (ε • R z)) _).trans
      (add_le_add (hx.2 z hz).2 (he z hz))) t ht
  apply hh.trans
  have hl : gronwallBound 0 K (η * ‖ε‖) T = η * M * ‖ε‖ := by
    unfold M
    by_cases h : K = 0
    · simp only [h, gronwallBound_K0]
      ring
    · simp only [gronwallBound_of_K_ne_0 h]
      ring
  rw [hl]
  apply mul_le_mul_of_nonneg_right _ hn
  have eq : η * (M+1) = c := div_mul_cancel₀ c (by positivity)
  linarith

/-- The derivative of the actual trajectory with respect to the launch
parameter is the reference solution at every time, including the endpoints. -/
theorem deriv (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hr : ∀ t ∈ Icc (-T) T, HasDerivAt R (R' t) t)
    (hs : ∀ᶠ ε : ℝ in 𝓝 0, X ε 0 = ε • R 0 ∧ ∀ t ∈ Icc (-T) T,
      HasDerivAt (X ε) (F t (X ε t)) t ∧
      ‖F t (X ε t) - F t (ε • R t)‖ ≤ K * ‖X ε t - ε • R t‖)
    (hd : ∀ η : ℝ, 0 < η → ∀ᶠ ε : ℝ in 𝓝 0, ∀ t ∈ Icc (-T) T,
      ‖F t (ε • R t) - ε • R' t‖ ≤ η * ‖ε‖)
    (t : ℝ) (ht : t ∈ Icc (-T) T) : HasDerivAt (fun ε => X ε t) (R t) 0 := by
  have hu := uniform hT hK hr hs hd
  have h0 : X 0 t = 0 := by simpa using (hu 1 one_pos).self_of_nhds t ht
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hu c hc] with ε he
  simpa only [zero_add,h0,sub_zero] using he t ht


end PlasmaLean.Circular.FlowVariation
