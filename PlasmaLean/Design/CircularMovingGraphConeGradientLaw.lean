/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphConeGradientControl

/-! # Direct peak comparison for mollified planar gradients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Cone
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Bath.Burn.Rel Bath.Burn.Rel.Mild Bath.Burn.Rel.Mild.Column
open Bath.Burn.Rel.Kernel Bath.Burn.Rel.Kernel.Local Bath.Burn.Rel.Kernel.Local.Reaction
open Flight Flight.Species Change.Variation Change.Multiplier

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {V : Fin 6 → ℝ → ℝ} {a h ε B t : ℝ} {α : Fin 6 → ℝ}

/-- The error can be made arbitrarily small independently for each test.
The normal smoothing may be absent. The normal cutoff may be supported up to R. -/
def SmoothedLaw (A R ε : ℝ) (V : Fin 6 → ℝ → ℝ) (f u : Box) : Prop :=
  ∀ ρ χ, NormalTest T ρ → TangentTest χ →
  ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ t, 0 ≤ ψ t) →
  ∀ δ : ℝ, 0 < δ → ∃ h ∈ Ioc 0 ε, ∃ a ∈ Icc (0:ℝ) 1,
    (∫ t in Icc 0 T, ψ t * (∫ z, ρ z * ∫ x, χ x * u.val t z x)) ≤
      (∫ s in Icc 0 T, (A*u.mass s + A*(∫ y, demand r f V R a h s y)) *
        (∫ t in s..T, ψ t)) + δ

variable {A C R N : ℝ} {f u : Box}

theorem local_of_smoothing (law : SmoothedLaw r A R ε V f u)
    (w : ∀ i, Weight ε (V i)) (g : ∀ᵐ t ∂volume.restrict (Icc 0 T), ControlAt r f V ε B t)
    (wd : u.Wedge T) (p : 0 ≤ A) (c : A ≤ C) (v : A * (envelopeFactor R * B) ≤ N) :
    LocalMass T u (fun t => C*u.mass t + N*f.peak t) := by
  intro ρ χ d₁ d₂ ψ k cp n
  apply le_of_forall_pos_le_add
  intro δ d₀
  obtain ⟨j,pj,b,pb,l⟩ := law ρ χ d₁ d₂ ψ k cp n δ d₀
  apply l.trans
  apply add_le_add_left
  have m := ((u.mass_integrable wd).const_mul C).add ((f.peak_integrable T).const_mul N)
  have y : Continuous (fun s => ∫ t in s..T, ψ t) := by
    have x (s : ℝ) : HasDerivAt (fun s => ∫ t in s..T, ψ t) (-ψ s) s :=
      intervalIntegral.integral_hasDerivAt_left (k.continuous.intervalIntegrable _ _)
        k.continuous.stronglyMeasurable.stronglyMeasurableAtFilter k.continuous.continuousAt
    exact continuous_iff_continuousAt.mpr fun s => (x s).continuousAt
  have i := IntegrableOn.mul_continuousOn m y.continuousOn isCompact_Icc
  refine integral_mono_of_nonneg ?_ i ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact mul_nonneg (add_nonneg (mul_nonneg p (integral_nonneg (u.col_pos s)))
      (mul_nonneg p (integral_nonneg (demand_nonneg r f w _ _ _ _))))
      (intervalIntegral.integral_nonneg hs.2 (fun t _ => n t))
  filter_upwards [ae_restrict_mem measurableSet_Icc,g] with s hs gs
  have z := (gs R j pj b pb).2
  exact mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_right c (integral_nonneg (u.col_pos s)))
    ((mul_le_mul_of_nonneg_left z p).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right v (f.peak_nonneg _))))
    (intervalIntegral.integral_nonneg hs.2 (fun t _ => n t))

theorem spherical_smoothed {L₀ : ℝ} (f u g : Box) (E : ℕ → Box)
    (base : 1 ≤ L₀) (weight : (∫ x, beta x) ≤ L₀)
    (box : (∫ x, beta x)*u.bound ≤ L₀)
    (wa : f.Wedge T) (wd : u.Wedge T) (wh : g.Wedge T) (we : ∀ n, (E n).Wedge T)
    (b : 0 ≤ B) (w : Translations r α B)
    (p : 0 ≤ A) (ordinary : SmoothedLaw r A R 1 (fun _ _ => 1) f u)
    (singular : ∀ n, SmoothedLaw r A R (cutoff n) (collisionWeights α n) f (E n))
    (cut : ∀ n, ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ᵐ z : ℝ, ∀ᵐ x,
      g.val s z x ≤ L₀*(E n).val s z x + L₀*cutoff n)
    (field : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ z : ℝ, ∀ᵐ x,
      f.val t z x ≤ L₀ * retarded (packet u f g t) t z x) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ z, ∀ᵐ x,
      f.val t z x = 0 ∧ u.val t z x = 0 ∧ g.val t z x = 0 ∧ ∀ n, (E n).val t z x = 0 := by
  obtain ⟨D₀,_,j⟩ := control_of_translations r f b w
  let C := max A (A * (envelopeFactor R * D₀))
  have k : A ≤ C := le_max_left _ _
  have l : A * (envelopeFactor R * D₀) ≤ C := le_max_right _ _
  refine spherical_local f u g E r.pt.le base weight box wa wd wh we (p.trans k) ?_ ?_ cut field
  · exact local_of_smoothing r ordinary (fun _ => one_weight 1)
      (j.mono fun _ h => h.1) wd p k l
  intro n
  refine local_of_smoothing r (singular n) (active_weight α n)
    (j.mono fun _ h => h.2 n) (we n) p k ?_
  rw [← mul_assoc,← mul_assoc]
  rw [← mul_assoc] at l
  exact mul_le_mul_of_nonneg_right l (scale_pos _).le

end PlasmaLean.Circular.Construction.Flow.Persist.Cone
