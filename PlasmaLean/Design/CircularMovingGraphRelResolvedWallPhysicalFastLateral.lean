/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastMarginal
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformHigh

/-! # Vanishing of the high shell on the backward cones -/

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

variable {w : Space → ℝ}

/-- Local weighted L¹ convergence implies a uniform almost-everywhere lateral estimate,
including when the angular rates vary and are unbounded. -/
theorem shell_lateral (i : Fin 6) (pl : 0 ≤ L) (p : 0 ≤ T)
    (dw : ContDiff ℝ 1 w) (pw : ∀ z, 0 ≤ w z)
    (jw : ∀ x y, ‖x‖ = ‖y‖ → w x = w y)
    (k : IsCompact X) (mk : MeasurableSet K)
    (cover : ∀ x ∈ K, closedBall x T ⊆ X) (hz : ∀ x ∈ K, |c.axial x|+T ≤ R)
    (pc : 0 ≤ C)
    (obs : ∀ᶠ j in atTop, Observed q m pm (h j) A T ρ M N X (Y j))
    (me : ∀ j, Measurable (Function.uncurry (Y j i)))
    (box : ∀ j, ∀ᵐ y ∂zone T X L, |Function.uncurry (shellDensity w (Y j i)) y| ≤ C)
    (lim : Tendsto (fun j => ∫ y, |Function.uncurry (shellDensity w (Y j i)) y| ∂zone T X L) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ᵐ z ∂volume.restrict (K ×ˢ Icc 0 T),
        |discrepancy (cost L (Function.uncurry (shellDensity w (Y j i)))) z| ≤ ε := by
  have cont : Continuous (fun z => ‖Average.V (m i) z‖) :=
    ((speed_bounded pm).1.comp (continuous_const.prodMk continuous_id :
      Continuous (fun z : Space => (i,z)))).norm
  obtain ⟨z,_,u⟩ := (isCompact_closedBall (0:Space) L).exists_isMaxOn
    ⟨0,mem_closedBall_self pl⟩ cont.continuousOn
  have y (j) : Measurable (Function.uncurry (shellDensity w (Y j i))) :=
    shell_meas dw (me j)
  have : IsFiniteMeasure (volume.restrict (sectionSet T X)) := Comparison.section_finite T k
  have : IsFiniteMeasure (volume.restrict (closedBall (0:Space) L)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  exact trace c mk (Retarded.sublight (pm i) z) (norm_nonneg _) p hz cover y
    (fun j => Integrable.of_bound (y j).aestronglyMeasurable C (box j)) lim
    (shell_replacements c i pl p (fun _ hp => u (mem_closedBall_zero_iff.mpr hp)) dw pw jw k cover pc obs me
      (Eventually.of_forall box))

/-- A unit plateau transfers the lateral estimate to the full high tail. -/
theorem shell_high (i : Fin 6) (pl : 0 ≤ L) (p : 0 ≤ T)
    (dw : ContDiff ℝ 1 w) (pw : ∀ z, 0 ≤ w z)
    (jw : ∀ x y, ‖x‖ = ‖y‖ → w x = w y)
    {Q : ℝ} (act : ∀ p : Space, Q < ‖p‖ → w p = 1)
    (k : IsCompact X) (mk : MeasurableSet K)
    (cover : ∀ x ∈ K, closedBall x T ⊆ X) (hz : ∀ x ∈ K, |c.axial x|+T ≤ R)
    (pc : 0 ≤ C)
    (obs : ∀ᶠ j in atTop, Observed q m pm (h j) A T ρ M N X (Y j))
    (me : ∀ j, Measurable (Function.uncurry (Y j i)))
    (box : ∀ j, ∀ᵐ y ∂zone T X L, |Function.uncurry (shellDensity w (Y j i)) y| ≤ C)
    (lim : Tendsto (fun j => ∫ y, |Function.uncurry (shellDensity w (Y j i)) y| ∂zone T X L) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ᵐ z ∂volume.restrict (K ×ˢ Icc 0 T),
        discrepancy (high L Q (Function.uncurry (Y j i))) z ≤ ε := by
  intro ε pe
  have lo := shell_lateral c i pl p dw pw jw k mk cover hz pc obs me box lim ε pe
  filter_upwards [lo] with j hj
  let U := Function.uncurry (Y j i)
  let V := Function.uncurry (shellDensity w (Y j i))
  have ve : (fun y => U y - (U y - V y)) = V := by ext; simp
  have : IsFiniteMeasure (volume.restrict (sectionSet T X)) := Comparison.section_finite T k
  have : IsFiniteMeasure (volume.restrict (closedBall (0:Space) L)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have m : Measurable V := shell_meas dw (me j)
  have g : Integrable V (zone T X L) :=
    Integrable.of_bound m.aestronglyMeasurable C (box j)

  have d := high_trace (Y:=U) (H:=fun y => U y - V y) (A:=Q) (L:=L) mk cover
    (me j) (by rw [ve]; exact m) (by rw [ve]; exact g)
    (Eventually.of_forall fun x => Eventually.of_forall fun p h => by
      simp [V,U,shellDensity,act _ h])
  rw [ve] at d
  filter_upwards [d,hj] with x hx j
  exact hx.trans ((le_abs_self _).trans j)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
