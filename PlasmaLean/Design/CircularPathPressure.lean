/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSelectedTrace
public import PlasmaLean.Design.CircularUniformPressure

/-! # Exact pressure and zero current on every poloidal section -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {p : Poly} {U z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem IrrationalTorus.path_pressure (h : IrrationalTorus p U z ι) (hh : IsHarmonic p)
    {L μ pi po : ℝ} (hl : 0 < L) (hp : 0 < μ) (jump : po < pi) :
    let K := torusMap U z
    let B := fun q => L • target p (K q)
    let t := μ*(pi-po)
    let A := pressureMetric K B t
    ∃ (F : ℝ × ℝ → ℝ) (C : NNReal) (O : Space → Space),
      LipschitzWith C F ∧ PeriodLift A (criticalPeriod A) F ∧ ViscosityEikonal A F ∧
      PressureTests K B t F ∧ SelectedTrace K B t F O ∧
      (∀ q, pi + ‖B q‖^2/(2*μ) = po + ‖O (K q)‖^2/(2*μ)) ∧
      (∀ u, IntervalIntegrable (fun x =>
        ⟪O (poloidalLoop U z u x),deriv (poloidalLoop U z u) x⟫) volume (-π) π ∧
        loopCurrent μ O U z u = 0) ∧
      (∀ᵐ q ∂volume.prod volume, ContinuousAt (O ∘ K) q ∧ O (K q) = surfaceGrad K F q) := by
  intro K B t A
  have emb := h.2.2.2.2.1
  have b : TraceForm K B 1 (L*(4*π)) := (h.seed_form hh).smul L
  have pos : 0 < t := mul_pos hp (sub_pos.mpr jump)
  obtain ⟨a,_,pa,_,bounds⟩ := h.seed_norm_bounds hh
  have nz (q) : B q ≠ 0 :=
    smul_ne_zero hl.ne' (norm_pos_iff.mp (pa.trans_le (bounds q).1))
  obtain ⟨F,C,lf,per,sol,tests,law⟩ := b.viscosity emb pos.le
  obtain ⟨O,sel⟩ := b.select emb nz pos.le lf per sol law
  refine ⟨F,C,O,lf,per,sol,tests,sel,?_,sel.1.current per.2.1 μ,?_⟩
  · intro q
    rw [show ‖O (K q)‖^2 = _ from (sel.2 q).2.1]
    unfold t
    field_simp
    ring
  filter_upwards [lf.ae_differentiableAt] with q df
  exact ((sel.2 q).2.2.2 df).symm

theorem IrrationalTorus.uniform_path_pressure (h : IrrationalTorus p U z ι) (hh : IsHarmonic p)
    {ε : ℝ} (pe : 0 < ε) :
    let K := torusMap U z
    let B := target p ∘ K
    ∀ᶠ t : ℝ in 𝓝[>] 0, let A := pressureMetric K B t
      ∃ (F : ℝ × ℝ → ℝ) (C : NNReal) (O : Space → Space),
        LipschitzWith C F ∧ PeriodLift A (criticalPeriod A) F ∧ ViscosityEikonal A F ∧
        PressureTests K B t F ∧ SelectedTrace K B t F O ∧
        ∀ q, ‖O (K q)-B q‖ < ε ∧ 0 < ⟪O (K q),B q⟫ := by
  intro K B
  have emb := h.2.2.2.2.1
  have b := h.seed_form hh
  obtain ⟨a,_,pa,_,bounds⟩ := h.seed_norm_bounds hh
  have nz (q) : B q ≠ 0 := norm_pos_iff.mp (pa.trans_le (bounds q).1)
  let δ := min ε a
  have pd : 0 < δ := lt_min pe pa
  filter_upwards [h.uniform_pressure hh (half_pos pd),self_mem_nhdsWithin] with t ht tp
  intro A
  obtain ⟨F,C,lf,per,sol,tests,law,_⟩ := ht
  obtain ⟨O,sel⟩ := b.select emb nz (show 0 < t from tp).le lf per sol
    (fun x d => (law x d).1)
  refine ⟨F,C,O,lf,per,sol,tests,sel,?_⟩
  intro q
  obtain ⟨_,bal,⟨J,⟨x,dx,tx,dp⟩,e⟩,_⟩ := sel.2 q
  have near : ‖O (K q)-B q‖ < δ := by
    rw [show O (K q) = _ from e]
    have l := surfaceGrad_limit tx dp (emb.contDiff_torusMap.continuous_fderiv (by norm_num))
      (emb.immersion q)
    exact lt_of_le_of_lt (le_of_tendsto (l.sub ((b.1.continuous.tendsto q).comp tx)).norm
      (Eventually.of_forall fun n => (law (x n) (dx n)).2.1.le)) (half_lt_self pd)
  refine ⟨near.trans_le (min_le_left _ _),?_⟩
  have low : δ ≤ ‖B q‖ := (min_le_right ε a).trans (bounds q).1
  nlinarith [norm_sub_sq_real (O (K q)) (B q),norm_nonneg (O (K q)-B q),
    sq_nonneg ‖O (K q)‖]

end PlasmaLean.Circular.Construction.Flow
