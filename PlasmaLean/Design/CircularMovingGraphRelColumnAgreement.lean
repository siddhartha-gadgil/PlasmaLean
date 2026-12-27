/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnDrivenCost
public import PlasmaLean.Design.CircularMovingGraphRelColumnConeWeight

/-! # Absorption of the full phase and driven field discrepancies -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

open Kernel.Local.Reaction Planar
open Average (Spacetime)


variable {T e M P D Z L A : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {V : ℝ → Cell} {χ : Pulse.Exterior.Profile} {ψ : ℝ × Space → ℝ}

namespace Realization

theorem electric_le (w : RayWeight A ψ) (i : Integrable (r.fieldMass ψ) (strip A)) :
    (∫ x, r.electricMass ψ x ∂strip A) ≤ ∫ x, r.fieldMass ψ x ∂strip A := by
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg (norm_nonneg _) (w.pos _)) i ?_
  exact ae_of_all _ fun _ => mul_le_mul_of_nonneg_right
    (norm_fst_le (r.Y _)) (w.pos _)

theorem absorb {x y u q : ℝ} (ha : A ∈ Ioo 0 T)
    (p : 0 ≤ x) (v : 0 ≤ u) (l : 0 ≤ q)
    (a : x ≤ u*y / (1+u*(10*(T*q)))) (c : y ≤ 10*(A*(q*x))) :
    x = 0 := by
  have pt := ha.1.trans ha.2
  have k := (le_div_iff₀ (by positivity : 0 < 1+u*(10*(T*q)))).mp a
  have i := mul_le_mul_of_nonneg_left
    (c.trans (show 10*(A*(q*x)) ≤ 10*(T*(q*x)) by gcongr; exact ha.2.le)) v
  linarith only [p,k,i]

theorem agreement (v : r.Reference V χ) :
    ∃ α : ℝ, 0 ≤ α ∧ ∀ {A : ℝ}, A ∈ Ioo 0 T → ∀ {ψ : ℝ × Space → ℝ},
      RayWeight A ψ → ContDiff ℝ 1 ψ →
      (∀ t ∈ Ioo 0 A, ∀ x u, ‖u‖ ≤ 1 → fderiv ℝ ψ (t,x) (1,u) ≤ -α * ψ (t,x)) →
      (∀ t x, x ∉ ball (0:Space) r.b → ψ (t,x) = 0) →
      (∀ t ∈ Ioc 0 A, ∀ x : Space, ψ (t,x) ≠ 0 → Line.electric H 0 (t,x 2) = 0) →
      (∀ᵐ x, ψ (0,x) ≠ 0 → atPoint r.x₀ x = V 0) →
      ∀ᵐ x ∂strip A, 0 < ψ x →
        cellsOf L (linePhase r.b r.g) (projectLine x) = V x.1 ∧ r.Y (projectLine x) = 0 := by
  obtain ⟨B,b,k⟩ := r.measured v
  have p := r.pt
  have u := r.src.safe.loss
  refine ⟨r.slope B,by unfold slope; positivity,?_⟩
  intro A ha ψ w c dψ off free init
  have h := k ha c w.compact w.pos dψ off free init
  have j := r.driven_cost v ha w off h.1
  have non : 0 ≤ᵐ[strip A] deviationMass ψ (density L r.g) V :=
    ae_of_all _ fun _ => mul_nonneg (norm_nonneg _) (w.pos _)
  have mass := absorb ha (integral_nonneg_of_ae non) b (norm_nonneg _)
    h.2 ((r.electric_le w j.1).trans j.2)
  have f : 0 ≤ᵐ[strip A] r.fieldMass ψ :=
    ae_of_all _ fun _ => mul_nonneg (norm_nonneg _) (w.pos _)
  have z := j.2
  rw [mass,mul_zero,mul_zero,mul_zero] at z
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae non h.1).mp mass,
    (integral_eq_zero_iff_of_nonneg_ae f j.1).mp (le_antisymm z (integral_nonneg_of_ae f)),
    ae_mono (strip_mono ha.2.le) r.broad] with x e₁ e₂ r' hx
  have loc := r' (le_of_lt (mem_ball_zero_iff.mp
    (by_contra fun n => hx.ne' (off x.1 x.2 n))))
  unfold deviationMass at e₁
  unfold fieldMass at e₂
  exact ⟨loc.trans (sub_eq_zero.mp (norm_eq_zero.mp
    ((mul_eq_zero.mp e₁).resolve_right hx.ne'))),
    norm_eq_zero.mp ((mul_eq_zero.mp e₂).resolve_right hx.ne')⟩

end Realization

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
