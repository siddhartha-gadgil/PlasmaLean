/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltLapShiftDerivative

/-! # Differentiation of a compactly supported kinetic moment in a test parameter -/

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


open RelJump

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (r : Pulse a h m pm k p D δ R x₀ u₀ u f)


variable {b : Kernel} {K : Space → ℝ} {t ξ s : ℝ}

namespace Triangle

theorem moment_derivative {φ ψ : ℝ → Weight} {C : Set (ℝ × Point)} {u : Total}
    (c : ∀ v i, Continuous (φ v i))
    (d : ∀ i, Continuous (fun x : ℝ × ℝ × Point => ψ x.1 i x.2))
    (j : ∀ v i z, HasDerivAt (fun r => φ r i z) (ψ v i z) v)
    (cp : IsCompact C) (off : ∀ᵐ z ∂ν, (s,z.1,z.2.2) ∉ C → u z = 0) (v : ℝ) :
    HasDerivAt (fun r => moment (φ r) s u) (moment (ψ v) s u) v := by
  let I := Icc (v-1) (v+1)
  have a : I ∈ 𝓝 v := Icc_mem_nhds (by linarith) (by linarith)
  have k : IsCompact I := isCompact_Icc
  choose D b using fun i => (k.prod cp).exists_bound_of_continuousOn (d i).continuousOn
  let F := fun r z => u z * eval (φ r) s z
  let G := fun r z => u z * eval (ψ r) s z
  have fi : ∀ r, Integrable (F r) ν := fun r => moment_int (c r) cp off
  have gi : Integrable (G v) ν := moment_int (φ:=ψ v)
    (fun i => (d i).comp (continuous_const.prodMk continuous_id)) cp off
  have bound : ∀ᵐ z ∂ν, ∀ r ∈ I, ‖G r z‖ ≤ ‖u z‖ * ‖D‖ := by
    filter_upwards [off] with z hz r hr
    by_cases h : (s,z.1,z.2.2) ∈ C
    · unfold G
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((b z.2.1 (r,s,z.1,z.2.2) ⟨hr,h⟩).trans
          ((le_abs_self _).trans (norm_le_pi_norm D z.2.1))) (norm_nonneg _)
    simp [G,hz h]
  have diff : ∀ᵐ z ∂ν, ∀ r ∈ I, HasDerivAt (fun x => F x z) (G r z) r :=
    ae_of_all _ (fun z r _ => (j r z.2.1 (s,z.1,z.2.2)).const_mul (u z))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G) a
    (Eventually.of_forall fun r => (fi r).aestronglyMeasurable)
    (fi v) gi.aestronglyMeasurable bound ((L1.integrable_coeFn u).norm.mul_const _) diff).2

end Triangle

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
