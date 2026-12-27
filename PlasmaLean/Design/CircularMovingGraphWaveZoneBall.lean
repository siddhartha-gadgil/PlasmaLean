/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWaveZoneMild

/-! # Observation in a moving ball of the full kinetic phase space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
open Fields MeasureTheory Set Filter Topology

open Metric Real MaxwellGroup


variable {P : Type} [MeasurableSpace P] {μ : Measure P}

abbrev PhaseL2 (μ : Measure P) := Lp ℝ 2 ((volume : Measure Space).prod μ)

def cylinder (a : Space) (r : ℝ) (P : Type) := ball a r ×ˢ (univ : Set P)

theorem cylinder_meas (a : Space) (r : ℝ) : MeasurableSet (cylinder a r P) :=
  measurableSet_ball.prod MeasurableSet.univ

def insideBall (a : Space) (r : ℝ) (u : PhaseL2 μ) : PhaseL2 μ :=
  ((Lp.memLp u).indicator (cylinder_meas a r).nullMeasurableSet).toLp _

theorem ball_ae (a : Space) (r : ℝ) (u : PhaseL2 μ) :
    ⇑(insideBall a r u) =ᵐ[volume.prod μ] (cylinder a r P).indicator (⇑u) :=
  MemLp.coeFn_toLp _

theorem inside_le (a : Space) (r : ℝ) (u : PhaseL2 μ) : ‖insideBall a r u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [ball_ae a r u] with y e
  rw [e]
  by_cases d : y ∈ cylinder a r P <;> simp [d]

def restrictBall (a : Space) (r : ℝ) : PhaseL2 μ →L[ℝ] PhaseL2 μ :=
  LinearMap.mkContinuous
    { toFun := insideBall a r
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [ball_ae a r (u+v),ball_ae a r u,ball_ae a r v,
          Lp.coeFn_add u v,Lp.coeFn_add (insideBall a r u) (insideBall a r v)] with x b c d f g
        rw [b,g,Pi.add_apply,c,d]
        by_cases m : x ∈ cylinder a r P <;> simp only [indicator,m,ite_true,ite_false,f,
          Pi.add_apply,add_zero]
      map_smul' := by
        intro z u
        apply Lp.ext
        filter_upwards [ball_ae a r (z • u),ball_ae a r u,
          Lp.coeFn_smul z u,Lp.coeFn_smul z (insideBall a r u)] with x b c f g
        rw [RingHom.id_apply,b,g,Pi.smul_apply,c]
        by_cases m : x ∈ cylinder a r P <;> simp only [indicator,m,ite_true,ite_false,f,
          Pi.smul_apply,smul_zero] }
    1 (fun u => (inside_le a r u).trans_eq (one_mul _).symm)

theorem phase_sq (u : PhaseL2 μ) :
    ‖u‖^2 = ∫ p, u p^2 ∂volume.prod μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp [sq]

theorem restricted_sq (a : Space) (r : ℝ) (u : PhaseL2 μ) :
    ‖restrictBall a r u‖^2 = ∫ p in cylinder a r P, u p^2 ∂volume.prod μ := by
  rw [phase_sq,← integral_indicator (cylinder_meas _ _)]
  apply integral_congr_ae
  filter_upwards [ball_ae a r u] with x e
  change insideBall a r u x ^ 2 = _
  rw [e]
  by_cases m : x ∈ cylinder a r P <;> simp [m]

theorem restricted_defect [SFinite μ] (a : Space) (r : ℝ) (u : PhaseL2 μ) :
    ‖restrictBall a r u‖ = defect μ u a r := by
  have i := (Lp.memLp u).integrable_sq
  rw [← Real.sqrt_sq (norm_nonneg _),restricted_sq,cylinder,
    setIntegral_prod _ i.integrableOn,defect]
  simp only [setIntegral_univ,massSq]

theorem restricted_cont (a : Space) (R : ℝ) (u : PhaseL2 μ) :
    Tendsto (fun r => restrictBall a r u) (𝓝 R) (𝓝 (restrictBall a R u)) := by
  let f (r : ℝ) := (cylinder a r P).indicator (⇑u)
  let q (r : ℝ) (x : Space × P) := (f r x - f R x)^2
  have b : Tendsto (fun r => ∫ x, q r x ∂volume.prod μ) (𝓝 R)
      (𝓝 (∫ _ : Space × P, (0:ℝ) ∂volume.prod μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (Lp.memLp u).integrable_sq ?_
    · filter_upwards with r
      have i (r : ℝ) : AEStronglyMeasurable (f r) (volume.prod μ) :=
        (Lp.aestronglyMeasurable u).indicator (cylinder_meas _ _)
      exact ((i r).sub (i R)).pow _
    · filter_upwards with r
      filter_upwards with x
      unfold q f
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases c : x ∈ cylinder a r P <;> by_cases d : x ∈ cylinder a R P <;>
        simp [c,d,sq_nonneg]
    have z : ∀ᵐ x : Space, dist x a ≠ R :=
      ae_iff.mpr (by simpa [sphere] using Measure.addHaar_sphere volume a R)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae z] with x m
    refine tendsto_const_nhds.congr' ?_
    rcases lt_or_gt_of_ne m with p|p
    · filter_upwards [lt_mem_nhds p] with r b
      simp [q,f,cylinder,mem_ball,p,b]
    filter_upwards [gt_mem_nhds p] with r b
    simp [q,f,cylinder,mem_ball,not_lt.mpr p.le,not_lt.mpr b.le]
  simp only [integral_zero] at b
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have z := b.sqrt
  rw [sqrt_zero] at z
  refine z.congr' ?_
  filter_upwards with r
  refine (congrArg Real.sqrt ?_).trans (sqrt_sq (norm_nonneg _))
  rw [phase_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (restrictBall a r u) (restrictBall a R u),
    ball_ae a r u,ball_ae a R u] with x d j k
  rw [d,Pi.sub_apply,show restrictBall a r u x = f r x from j,
    show restrictBall a R u x = f R x from k]

theorem cut_joint (a : Space) :
    Continuous (fun p : ℝ × PhaseL2 μ => restrictBall a p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have y := ((continuous_snd.tendsto p).dist
    (tendsto_const_nhds (x := p.2))).add (((restricted_cont a p.1 p.2).comp
      (continuous_fst.tendsto p)).dist (tendsto_const_nhds (x := restrictBall a p.1 p.2)))
  simp only [dist_self,add_zero] at y
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) y
  refine (dist_triangle _ (restrictBall a q.1 p.2) _).trans (add_le_add_left ?_ _)
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact inside_le _ _ _

end PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
