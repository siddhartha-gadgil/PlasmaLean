/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularIsolation
public import PlasmaLean.Theory.Circular.LaunchDerivative
public import PlasmaLean.Theory.Circular.Fundamental

/-! # The variational equation at every nearby launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

def generator (p : Poly) (u : ℝ → Plane) (t : ℝ) : Plane →L[ℝ] Plane :=
  (fderiv ℝ (Function.uncurry (speed p)) (t,u t)).comp (ContinuousLinearMap.inr ℝ ℝ Plane)

theorem variation_at {T : ℝ} (g : Flow p T) (hh : IsHarmonic p) (hp : Seed.Fits p) (hT : 0 ≤ T) :
    ∀ᶠ z in 𝓝 (0:Plane), ∃ J : ℝ → Plane →L[ℝ] Plane,
      J 0 = ContinuousLinearMap.id ℝ Plane ∧
      (∀ s ∈ Icc (-T) T, HasFDerivAt (fun y => g.u y s) (J s) z) ∧
      ∀ t ∈ Icc (-T) T, ContDiffAt ℝ 1 (Function.uncurry (speed p)) (t,g.u z t) ∧
        HasDerivAt J ((generator p (g.u z) t).comp (J t)) t := by
  obtain ⟨r,K,hr,reg⟩ := velocity_tube hh hp T
  have good : ∀ᶠ z in 𝓝 (0:Plane), g.u z 0 = z ∧ ∀ t ∈ Icc (-T) T,
      HasDerivAt (g.u z) (speed p t (g.u z t)) t ∧ ‖g.u z t‖ < r/2 := by
    filter_upwards [g.solution,g.small hh hp _ (half_pos hr)] with z h b
    exact ⟨h.1,fun t ht => ⟨(h.2 t ht).1,b t ht⟩⟩
  filter_upwards [eventually_eventually_nhds.mpr good] with z gz
  have hz := gz.self_of_nhds
  have sm (t : ℝ) (ht : t ∈ Icc (-T) T) :
      ContDiffAt ℝ 1 (Function.uncurry (speed p)) (t,g.u z t) :=
    ((reg t ht).2 _ (by rw [Metric.mem_closedBall,dist_zero_right]; linarith [(hz.2 t ht).2])).2.2
  have ca : ContinuousOn (generator p (g.u z)) (Icc (-T) T) := by
    intro t ht
    have c : ContinuousAt (fun s => (s,g.u z s)) t :=
      continuousAt_id.prodMk (hz.2 t ht).1.continuousAt
    have a := ((sm t ht).continuousAt_fderiv one_ne_zero).comp
      (f := fun s => (s,g.u z s)) (x := t) c
    exact (a.clm_comp (continuousAt_const (y := ContinuousLinearMap.inr ℝ ℝ Plane))).continuousWithinAt
  obtain ⟨J,hj,dj⟩ := FlowVariation.fundamental hT ca
  refine ⟨J,hj,?_,fun t ht => ⟨sm t ht,dj t ht⟩⟩
  intro s hs
  apply FlowVariation.launch_derivative_at (F := speed p) (X := g.u) hT hr K.coe_nonneg
    (fun t ht _ hu _ hv => (reg t ht).1.norm_sub_le hu hv) gz sm hj
    _ (fun t ht => (dj t ht).continuousAt.continuousWithinAt) s hs
  intro t ht x
  simpa [generator] using (dj t ht).clm_apply (hasDerivAt_const t x)

theorem variation {T : ℝ} (g : Flow p T) (hh : IsHarmonic p) (hp : Seed.Fits p) (hT : 0 ≤ T) :
    ∀ᶠ z in 𝓝 (0:Plane), ∃ J : ℝ → Plane →L[ℝ] Plane,
      J 0 = ContinuousLinearMap.id ℝ Plane ∧
      HasFDerivAt (fun y => g.u y T) (J T) z ∧
      ∀ t ∈ Icc (-T) T, ContDiffAt ℝ 1 (Function.uncurry (speed p)) (t,g.u z t) ∧
        HasDerivAt J ((generator p (g.u z) t).comp (J t)) t := by
  filter_upwards [g.variation_at hh hp hT] with z hz
  obtain ⟨J,hj,hf,hd⟩ := hz
  exact ⟨J,hj,hf T ⟨neg_le_self hT,le_rfl⟩,hd⟩

end PlasmaLean.Circular.Construction.Flow
