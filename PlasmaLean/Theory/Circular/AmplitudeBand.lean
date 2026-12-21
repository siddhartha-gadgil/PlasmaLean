/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.AmplitudeReference

/-! # Amplitude scaling and restriction in time for guiding-centre bands -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Contract
open Set MeasureTheory PlasmaLean.Fields PlasmaLean.Kinetic.GCLittlejohn

variable {L : ℝ} {B : Space → Space}

variable {m q : ℝ} {axis : Set Space} {ν : Measure GCBirth} {S V : Set GCBirth}
    {E I : Set ℝ} {f d T t : ℝ}

/-- Field scaling preserves the guaranteed fraction and time, with the
corresponding changes to charge, magnetic moment, measure and pitch. -/
theorem GuidingCentreBand.rescale (h : GuidingCentreBand B m (L*q) axis ν S V E I f d T)
    (hL : 0 < L) :
    GuidingCentreBand (L • B) m q axis (ν.map (rescaleBirth L))
      (rescaleBirth L '' S) (rescaleBirth L '' V) E ((fun x => x/L) '' I) f d T := by
  have hn : q ≠ 0 := right_ne_zero_of_mul h.charge_ne
  have orbit (b : GCBirth) (γ : ℝ → Space × ℝ) (u : ℝ) :
      GCBirthOrbitOn (L • B) m q (rescaleBirth L b) γ u ↔
        GCBirthOrbitOn B m (L*q) b γ u :=
    amplitude_orbit B hL m q b.2.2 b.1 b.2.1 γ u
  refine ⟨h.mass_pos,hn,h.axis_nonempty,h.axis_compact,h.horizon_pos,h.excursion_nonneg,
    ?_,?_,?_⟩
  · rw [trappedReference_rescale hL]
    exact h.coverage.rescale hL
  · rintro _ ⟨b,hb,rfl⟩
    obtain ⟨γ,hγ⟩ := h.exists_orbit b hb
    exact ⟨γ,(orbit b γ T).mpr hγ⟩
  · rintro _ ⟨b,hb,rfl⟩ u hu γ hγ
    obtain ⟨nz,star,bound⟩ := h.controls b hb u hu γ ((orbit b γ u).mp hγ)
    rw [Pi.smul_apply,amplitude_BstarPar B hL]
    exact ⟨smul_ne_zero hL.ne' nz,mul_ne_zero hL.ne' star,bound⟩

theorem GuidingCentreBand.shorten (h : GuidingCentreBand B m q axis ν S V E I f d T)
    (ht : 0 < t) (le : t ≤ T) : GuidingCentreBand B m q axis ν S V E I f d t := by
  refine ⟨h.mass_pos,h.charge_ne,h.axis_nonempty,h.axis_compact,ht,h.excursion_nonneg,h.coverage,
    ?_,fun b hb u hu => h.controls b hb u (Icc_subset_Icc_right le hu)⟩
  intro b hb
  obtain ⟨γ,hγ⟩ := h.exists_orbit b hb
  exact ⟨γ,hγ.1,fun u hu => hγ.2 u (Icc_subset_Icc_right le hu)⟩

end PlasmaLean.Contract
