/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformLaw
public import PlasmaLean.Design.CircularMovingGraphRelResolvedUniformTest
public import PlasmaLean.Design.CircularMovingGraphRelResolvedUniformExact

/-! # Lateral convergence at arbitrary varying scattering rates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet Discrepancy.Comparison Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Spatial
variable (c : Coordinates) {T L v R C B A ρ M N : ℝ} {X K : Set Space}
    {f : Domain → ℝ} {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {rate : ℕ → Fin 6 → ℝ → ℝ} {h : ∀ n i, Measurable (rate n i)} {χ : Weight}
    {Y : ℕ → Fin 6 → Spacetime → Space → ℝ}

theorem replacements_radial (i : Fin 6) (pl : 0 ≤ L) (p : 0 ≤ T)
    (sub : ∀ z : Space, ‖z‖ ≤ L → ‖Average.V (m i) z‖ ≤ v)
    (dc : ∀ i, ContDiff ℝ 1 (χ i)) (kc : ∀ i, HasCompactSupport (χ i))
    (rad : Isotropic χ) (eq : ∀ i t, ∀ x ∈ X, ∀ p, χ i (t,x,p) = f ((t,c.axial x),p))
    (k : IsCompact X)
    (cover : ∀ x ∈ K, closedBall x T ⊆ X)
    (a : Measurable f) (b : ∀ x, |f x| ≤ B) (pc : 0 ≤ C)
    (obs : ∀ᶠ j in atTop, Observed q m pm (h j) A T ρ M N X (Y j))
    (me : ∀ j, Measurable (Function.uncurry (Y j i)))
    (box : ∀ᶠ j in atTop, ∀ᵐ y ∂zone T X L, |diff c f (Y j i) y| ≤ C) :
    Replacements c K T v R (fun j => cost L (diff c f (Y j i))) := by
  intro ε pe
  obtain ⟨n,ig,jg,price⟩ := exact_charge T R L p a b pc pe
  obtain ⟨D,d,r⟩ := isotropic_marginal pm q A T ρ M N dc kc k
    (ε:=1/(n+1:ℝ)) rad i (band_smooth n L) (band_compact n pl)
    (fun z => (band_bound n L z).1) (fun _ _ u => by unfold band; rw [u])
    (fun _ hy => band_range n pl hy) sub (delay_smooth n)
    (fun _ => Real.smoothTransition.nonneg _) (by
      unfold delay; rw [mul_zero,Real.smoothTransition.zero_of_nonpos le_rfl])
  refine ⟨D,d,?_⟩
  filter_upwards [obs,box] with j oj bj x hx
  obtain ⟨U,F,J,w,u,l⟩ := r oj (me j) x (cover x hx)
  refine ⟨U,F,J,_,w,u,ig,fun t _ => jg _ t,price,?_⟩
  have sb : volume.restrict (sectionSet T (closedBall x T)) ≤ volume.restrict (sectionSet T X) :=
    Measure.restrict_mono (show sectionSet T (closedBall x T) ⊆ sectionSet T X from fun _ hy => ⟨hy.1,cover x hx hy.2⟩) le_rfl
  have q := (stamp_preserving x T).quasiMeasurePreserving
  filter_upwards [l,q.ae (ae_mono sb (Measure.ae_ae_of_ae_prod bj)),
    q.ae (ae_restrict_mem (section_meas T measurableSet_closedBall))] with z hz bz iz
  rw [hz]
  exact compare_exact c i n pl a b (me j) z bz
    (fun p _ => eq i z.2 z.1 (cover x hx iz.2) p)

theorem uniform_radial (i : Fin 6) (pl : 0 ≤ L) (p : 0 ≤ T)
    (dc : ∀ i, ContDiff ℝ 1 (χ i)) (kc : ∀ i, HasCompactSupport (χ i))
    (rad : Isotropic χ) (eq : ∀ i t, ∀ x ∈ X, ∀ p, χ i (t,x,p) = f ((t,c.axial x),p))
    (k : IsCompact X) (mk : MeasurableSet K)
    (cover : ∀ x ∈ K, closedBall x T ⊆ X) (hz : ∀ x ∈ K, |c.axial x|+T ≤ R)
    (a : Measurable f) (b : ∀ x, |f x| ≤ B) (pc : 0 ≤ C)
    (obs : ∀ᶠ j in atTop, Observed q m pm (h j) A T ρ M N X (Y j))
    (me : ∀ j, Measurable (Function.uncurry (Y j i)))
    (box : ∀ j, ∀ᵐ y ∂zone T X L, |diff c f (Y j i) y| ≤ C)
    (lim : Tendsto (fun j => ∫ y, |diff c f (Y j i) y| ∂zone T X L) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ᵐ z ∂volume.restrict (K ×ˢ Icc 0 T),
        |discrepancy (cost L (diff c f (Y j i))) z| ≤ ε := by
  have cont : Continuous (fun z => ‖Average.V (m i) z‖) :=
    ((speed_bounded pm).1.comp (continuous_const.prodMk continuous_id :
      Continuous (fun z : Space => (i,z)))).norm
  obtain ⟨z,_,u⟩ := (isCompact_closedBall (0:Space) L).exists_isMaxOn
    ⟨0,mem_closedBall_self pl⟩ cont.continuousOn
  have y (j) : Measurable (diff c f (Y j i)) := by
    have ma : Continuous c.axial := by unfold Coordinates.axial; fun_prop
    exact (me j).sub (a.comp (by fun_prop : Measurable (fun z : XP =>
      ((z.1.fst,c.axial z.1.snd),z.2))))
  have : IsFiniteMeasure (volume.restrict (sectionSet T X)) := Comparison.section_finite T k
  have : IsFiniteMeasure (volume.restrict (closedBall (0:Space) L)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  exact trace c mk (Retarded.sublight (pm i) z) (norm_nonneg _) p hz cover y
    (fun j => Integrable.of_bound (y j).aestronglyMeasurable C (box j)) lim
    (replacements_radial c i pl p (fun _ hp => u (mem_closedBall_zero_iff.mpr hp)) dc kc rad eq k cover a b pc obs me
      (Eventually.of_forall box))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
