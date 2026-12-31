/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedUniformRadial

/-! # Radially weighted observations on backward cones -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet Discrepancy.Comparison Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Spatial
variable (c : Coordinates) {T L v R C A ρ M N : ℝ} {X K : Set Space}
    {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {rate : ℕ → Fin 6 → ℝ → ℝ} {h : ∀ n i, Measurable (rate n i)}
    {Y : ℕ → Fin 6 → Spacetime → Space → ℝ}

/-- Localize the measured density by a nonnegative radial weight. -/
def shellDensity (w : Space → ℝ) (Y : Spacetime → Space → ℝ) (x : Spacetime) (p : Space) :=
  Y x p * w p

variable {w : Space → ℝ}

theorem shell_meas {U : Spacetime → Space → ℝ} (d : ContDiff ℝ 1 w)
    (a : Measurable (Function.uncurry U)) :
    Measurable (Function.uncurry (shellDensity w U)) :=
  a.mul (d.continuous.measurable.comp measurable_snd)

theorem shell_marginal (i : Fin 6) (pw : ∀ p, 0 ≤ w p)
    (η : ℝ → ℝ) (u : Space → ℝ) (U : Spacetime → Space → ℝ) :
    marginal 0 (fun p => u p * w p) η U i = marginal 0 u η (shellDensity w U) i := by
  ext z
  unfold marginal
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  simp only [Pi.zero_apply,sub_zero,shellDensity,abs_mul,abs_of_nonneg (pw p)]
  ring

theorem shell_replacements (i : Fin 6) (pl : 0 ≤ L) (p : 0 ≤ T)
    (sub : ∀ z : Space, ‖z‖ ≤ L → ‖Average.V (m i) z‖ ≤ v)
    (dw : ContDiff ℝ 1 w) (pw : ∀ z, 0 ≤ w z)
    (jw : ∀ x y, ‖x‖ = ‖y‖ → w x = w y)
    (k : IsCompact X)
    (cover : ∀ x ∈ K, closedBall x T ⊆ X)
    (pc : 0 ≤ C)
    (obs : ∀ᶠ j in atTop, Observed q m pm (h j) A T ρ M N X (Y j))
    (me : ∀ j, Measurable (Function.uncurry (Y j i)))
    (box : ∀ᶠ j in atTop, ∀ᵐ y ∂zone T X L, |Function.uncurry (shellDensity w (Y j i)) y| ≤ C) :
    Replacements c K T v R (fun j => cost L (Function.uncurry (shellDensity w (Y j i)))) := by

  intro ε pe
  have a : Measurable (0 : Domain → ℝ) := measurable_const
  have b : ∀ z, |(0 : Domain → ℝ) z| ≤ 0 := by simp
  obtain ⟨n,ig,jg,price⟩ := exact_charge T R L p a b pc pe
  have h0 : Isotropic 0 := fun _ _ _ _ _ _ => rfl
  have d0 : ∀ i, ContDiff ℝ 1 ((0 : Weight) i) := fun _ => contDiff_const
  have k0 : ∀ i, HasCompactSupport ((0 : Weight) i) := fun _ => by simp [HasCompactSupport]
  obtain ⟨D,d,r⟩ := isotropic_marginal pm q A T ρ M N d0 k0 k
    (ε:=1/(n+1:ℝ)) h0 i ((band_smooth n L).mul dw) ((band_compact n pl).mul_right)
    (fun z => mul_nonneg (band_bound n L z).1 (pw z))
    (fun x y u => by simp only [band,u,jw x y u])
    (fun _ hy => band_range n pl (tsupport_mul_subset_left hy)) sub (delay_smooth n)
    (fun _ => Real.smoothTransition.nonneg _) (by
      unfold delay; rw [mul_zero,Real.smoothTransition.zero_of_nonpos le_rfl])
  refine ⟨D,d,?_⟩
  filter_upwards [obs,box] with j oj bj x hx
  obtain ⟨U,F,J,gw,u,l⟩ := r oj (me j) x (cover x hx)
  refine ⟨U,F,J,_,gw,u,ig,fun t _ => jg _ t,price,?_⟩
  have sb : volume.restrict (sectionSet T (closedBall x T)) ≤ volume.restrict (sectionSet T X) :=
    Measure.restrict_mono (show sectionSet T (closedBall x T) ⊆ sectionSet T X from fun _ hy => ⟨hy.1,cover x hx hy.2⟩) le_rfl
  have q := (stamp_preserving x T).quasiMeasurePreserving
  filter_upwards [l,q.ae (ae_mono sb (Measure.ae_ae_of_ae_prod bj))] with z hz bz

  have eq : diff c 0 (shellDensity w (Y j i)) = Function.uncurry (shellDensity w (Y j i)) := by
    funext z
    simp [diff,Function.uncurry]
  rw [hz,shell_marginal i pw]
  have cmp := compare_exact (χ:=0) c i n pl a b (shell_meas dw (me j)) z
    (by rw [eq]; exact bz) (fun _ _ => rfl)
  rw [eq] at cmp
  exact cmp

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
