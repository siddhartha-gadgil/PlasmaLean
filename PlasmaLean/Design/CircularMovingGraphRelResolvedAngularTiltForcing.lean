/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltOde

/-! # Solving the polynomial forcing equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

theorem monomial {c : ℝ → ℝ} (s : ContDiff ℝ ∞ c) (n : ℕ) (b : ℝ) :
    ∃ f, Poly f ∧ (∀ z, f 0 z = b*z^n) ∧
      ∀ t z, dt f t z = meridian 0 (f t) z + c t*z^n := by
  induction n using Nat.strong_induction_on generalizing b c with
  | ind n ih =>
    obtain ⟨d,h,d₀,d'⟩ := scalar_forcing s (((n:ℝ)+1)*((n:ℝ)+2)) b
    obtain ⟨g,u,g₀,g'⟩ : ∃ g, Poly g ∧ (∀ z, g 0 z = 0) ∧ ∀ t z,
        dt g t z = meridian 0 (g t) z + (d t*n*(n-1:ℝ)) * z^(n-2) := by
      by_cases p : 0 < n
      · have ce : ContDiff ℝ ∞ (fun t => d t*n*(n-1:ℝ)) :=
          (h.mul contDiff_const).mul contDiff_const
        simpa only [zero_mul] using ih (n-2) (by omega) ce 0
      have e : n = 0 := by omega
      subst n
      exact ⟨_,Poly.zero,fun _ => rfl,fun _ _ => by simp [dt,meridian]⟩
    refine ⟨_,(Poly.mono h n).add u,fun z => by rw [g₀,d₀,add_zero],?_⟩
    intro t z
    simp only [dt_add (Poly.mono h n) u,meridian_add _ (Poly.mono h n) u,dt_mono h,g',
      meridian_mono,d']
    ring

theorem Poly.force {g} (h : Poly g) :
    ∃ f, Poly f ∧ (∀ z, f 0 z = 0) ∧
      ∀ t z, dt f t z = meridian 0 (f t) z + g t z := by
  induction h with
  | mono s n => simpa only [zero_mul] using monomial s n 0
  | add _ _ i j =>
    obtain ⟨f,a,x,d⟩ := i
    obtain ⟨g,b,y,e⟩ := j
    refine ⟨_,a.add b,fun z => by rw [x,y,add_zero],?_⟩
    intro t z
    simp only [dt_add a b,meridian_add _ a b,d,e]
    ring

theorem Poly.start {g} (h : Poly g) (n : ℕ) :
    ∃ f, Poly f ∧ (∀ z, f 0 z = z^n) ∧
      ∀ t z, dt f t z = meridian 0 (f t) z + g t z := by
  obtain ⟨f,a,x,d⟩ := h.force
  obtain ⟨f₀,b,y,e⟩ := monomial (contDiff_const (c:=(0:ℝ))) n 1
  refine ⟨_,a.add b,fun z => by rw [x,y,one_mul,zero_add],?_⟩
  intro t z
  simp only [dt_add a b,meridian_add _ a b,d,e]
  ring

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
