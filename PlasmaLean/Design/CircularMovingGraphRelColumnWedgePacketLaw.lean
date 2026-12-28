/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketRecover

/-! # The additional field cost in the smoothed cone law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Packet
open Remove

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {R C ε h : ℝ} {α : Fin 6 → ℝ} {m : Fin 6 → Domain → ℝ}

/-- In addition to the error against the planar momentum derivative,
differentiation of the corrected test produces a field error against
its own gradient. Its integrated bound involves the field peak directly. -/
def SmoothedLawPlus (r : Realization T e M P D Z L d par angle H l r₀)
    (A Y ε ℓ : ℝ) (V : Fin 6 → ℝ → ℝ) (f u : Cone.Box) : Prop :=
  ∀ ρ χ, Cone.NormalTest T ρ → Cone.TangentTest χ →
  ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ t, 0 ≤ ψ t) →
  ∀ δ : ℝ, 0 < δ → ∃ h ∈ Ioc 0 ε, ∃ a ∈ Icc (0:ℝ) 1,
    (∫ t in Icc 0 T, ψ t * (∫ z, ρ z * ∫ x, χ x * u.val t z x)) ≤
      (∫ s in Icc 0 T, (A*u.mass s + A*(∫ y, Cone.demand r f V Y a h s y) +
        A*ℓ*f.peak s) * (∫ t in s..T, ψ t)) + δ

theorem local_plus {V : Fin 6 → ℝ → ℝ} {f u : Cone.Box} {A B Y N ℓ : ℝ}
    (law : SmoothedLawPlus r A Y ε ℓ V f u)
    (w : ∀ i, Variation.Weight ε (V i))
    (g : ∀ᵐ t ∂volume.restrict (Icc 0 T), Cone.ControlAt r f V ε B t)
    (wd : u.Wedge T) (p : 0 ≤ A) (l : 0 ≤ ℓ) (c : A ≤ C)
    (v : A*(Cone.envelopeFactor Y*B) + A*ℓ ≤ N) :
    Cone.LocalMass T u (fun t => C*u.mass t + N*f.peak t) := by
  intro ρ χ d₁ d₂ ψ k cp n
  apply le_of_forall_pos_le_add
  intro δ d₀
  obtain ⟨j,pj,b,pb,m⟩ := law ρ χ d₁ d₂ ψ k cp n δ d₀
  apply m.trans
  apply add_le_add_left
  have I := ((u.mass_integrable wd).const_mul C).add ((f.peak_integrable T).const_mul N)
  have y : Continuous (fun s => ∫ t in s..T, ψ t) := by
    have x (s : ℝ) : HasDerivAt (fun s => ∫ t in s..T, ψ t) (-ψ s) s :=
      intervalIntegral.integral_hasDerivAt_left (k.continuous.intervalIntegrable _ _)
        k.continuous.stronglyMeasurable.stronglyMeasurableAtFilter k.continuous.continuousAt
    exact continuous_iff_continuousAt.mpr fun s => (x s).continuousAt
  have i := IntegrableOn.mul_continuousOn I y.continuousOn isCompact_Icc
  refine integral_mono_of_nonneg ?_ i ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    refine mul_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_)
      (intervalIntegral.integral_nonneg hs.2 (fun t _ => n t))
    · exact mul_nonneg p (integral_nonneg (u.col_pos s))
    · exact mul_nonneg p (integral_nonneg (Cone.demand_nonneg r f w _ _ _ _))
    · exact mul_nonneg (mul_nonneg p l) (f.peak_nonneg _)
  filter_upwards [ae_restrict_mem measurableSet_Icc,g] with s hs gs
  have z := (gs Y j pj b pb).2
  refine mul_le_mul_of_nonneg_right ?_ (intervalIntegral.integral_nonneg hs.2 (fun t _ => n t))
  rw [add_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right c (integral_nonneg (u.col_pos s))) ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left z p) le_rfl).trans ?_
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right v (f.peak_nonneg _)

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
