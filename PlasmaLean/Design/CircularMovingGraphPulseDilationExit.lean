/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphPulseDilation

/-! # First-exit fractions at physical charge after geometric dilation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Liouville
open Set MeasureTheory Lorentz Fields

variable {B : Space → Space} {U : Set Space} {a β L T δ : ℝ}

/-- A stretched domain and stretched time interval give the unit Lorentz
multiplier at the original field strength. The inverse temperature is unchanged. -/
theorem ExitBelow.dilate (h : ExitBelow B U a β L T δ) (pl : 0 < L) :
    ExitBelow (fun x => B (L⁻¹ • x)) ((fun x => L • x) '' U) a β 1 (L*T) δ := by
  obtain ⟨φ,start,ode,bij,bound⟩ := h
  let E := phaseEquiv pl
  let ψ := fun (t : ℝ) (x : Phase) => E (φ (L⁻¹*t) (E.symm x))
  let D : Space → Space := fun x => L • x
  let P := fun x : Phase => (WithLp.toLp 2 (position x) : Space)
  have ep (x : Phase) : P (E x) = D (P x) := phase_position L x
  have inj : Function.Injective D := by
    intro x y eq
    simpa only [D,inv_smul_smul₀ pl.ne'] using congrArg (fun t : Space => L⁻¹ • t) eq
  have mem (x : Phase) : P (E x) ∈ D '' U ↔ P x ∈ U := by
    rw [ep]
    exact ⟨fun ⟨y,m,e⟩ => inj e ▸ m,fun m => ⟨P x,m,rfl⟩⟩
  have back (x : Phase) (hx : P (E x) ∈ closure (D '' U)) : P x ∈ closure U := by
    have sub : D '' U ⊆ (fun x => L⁻¹ • x) ⁻¹' closure U := by
      rintro _ ⟨y,hy,rfl⟩
      change L⁻¹ • (L • y) ∈ closure U
      rw [inv_smul_smul₀ pl.ne']
      exact subset_closure hy
    have b := closure_minimal sub (isClosed_closure.preimage
      (show Continuous (fun x : Space => L⁻¹ • x) by fun_prop)) hx
    rw [mem_preimage,ep] at b
    simpa only [D,inv_smul_smul₀ pl.ne'] using b
  refine ⟨ψ,fun x => by simp [ψ,start],?_,fun t =>
    E.bijective.comp ((bij (L⁻¹*t)).comp E.symm.bijective),?_⟩
  · intro x t hx
    have der := ode (E.symm x) (L⁻¹*t) (back _ hx)
    have d := E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ der
    have h' := d.scomp t ((hasDerivAt_id' t).const_mul L⁻¹)
    rw [mul_one] at h'
    rw [← phase_lorentz pl a B (φ (L⁻¹*t) (E.symm x))]
    exact h'
  intro H ph ht en
  have ph' := mul_nonneg (inv_pos.mpr pl).le ph
  have ht' : L⁻¹*H ≤ T := (inv_mul_le_iff₀ pl).mpr ht
  obtain ⟨pos,small⟩ := bound _ ph' ht' en
  obtain ⟨c,pc,mass⟩ := phase_measure pl
  let μ := ensemble (weight β en)
  have birth : P ⁻¹' (D '' U) = E.symm ⁻¹' (P ⁻¹' U) := by
    ext x
    simpa only [mem_preimage,E.apply_symm_apply] using mem (E.symm x)
  have hit : {x | ∃ t ∈ Icc 0 H, P (ψ t x) ∉ D '' U} =
      E.symm ⁻¹' {x | ∃ t ∈ Icc 0 (L⁻¹*H), P (φ t x) ∉ U} := by
    ext x
    constructor
    · rintro ⟨t,⟨pt,th⟩,out⟩
      exact ⟨L⁻¹*t,⟨mul_nonneg (inv_pos.mpr pl).le pt,
        mul_le_mul_of_nonneg_left th (inv_pos.mpr pl).le⟩,mt (mem _).mpr out⟩
    · rintro ⟨t,⟨pt,th⟩,out⟩
      refine ⟨L*t,⟨mul_nonneg pl.le pt,(le_inv_mul_iff₀ pl).mp th⟩,?_⟩
      unfold ψ
      rw [inv_mul_cancel_left₀ pl.ne',mem]
      exact out
  change 0 < μ.real (P ⁻¹' (D '' U)) ∧
    μ.real (P ⁻¹' (D '' U) ∩ {x | ∃ t ∈ Icc 0 H, P (ψ t x) ∉ D '' U}) /
      μ.real (P ⁻¹' (D '' U)) < δ
  unfold μ
  rw [birth,hit,← preimage_inter,mass,mass,mul_div_mul_left _ _ pc.ne']
  exact ⟨mul_pos pc pos,small⟩

open Filter Topology

/-- For finitely many regions and species, choose a common geometric
scale after fixing the desired positive duration and the loss tolerance.
The horizon here is the requested time in the enlarged device. -/
theorem simultaneous_dilated_exit {ι : Type*} [Finite ι] {U : ι → Set Space}
    {a β : ι → ℝ} (cells : ∀ i, ThermalExit B (U i))
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, 0 < β i) (pd : 0 < δ) (pt : 0 < T) :
    ∀ᶠ L : ℝ in atTop, ∀ i, ExitBelow (fun x => B (L⁻¹ • x))
      ((fun x => L • x) '' U i) (a i) (β i) 1 T δ := by
  have slow : Tendsto (fun L : ℝ => T / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [simultaneous_exit (T := fun _ => T) cells ha hb pd slow,
    eventually_ge_atTop (1 : ℝ)] with L good hl i
  obtain ⟨φ,start,ode,bij,bound⟩ := (good i).dilate (zero_lt_one.trans_le hl)
  exact ⟨φ,start,ode,bij,fun H ph ht => bound H ph
    (ht.trans (le_mul_of_one_le_left pt.le hl))⟩

end PlasmaLean.Circular.Liouville
