/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTube
public import PlasmaLean.Theory.Circular.TubeFlow

/-! # Field-line trajectories for small launches around the circular axis -/

@[expose] public section
noncomputable section

namespace PlasmaLean.Circular.Axis
open Harmonic PolynomialField Vacuum Design.RationalStellarator Real Set Filter Topology

/-- Angular velocity in the meridional chart with paired coordinates. -/
def speed (p : Poly) (t : ℝ) (z : ℝ × ℝ) := velocity p t z.1 z.2

/-- On every prescribed finite angular window, sufficiently small initial
offsets produce genuine field-line solutions in a common nonsingular tube. -/
theorem trajectories {p : Poly} {T : ℝ} (hh : IsHarmonic p) (hp : Seed.Fits p) (hT : 0 ≤ T) :
    ∃ (r : ℝ) (K : NNReal) (u : ℝ × ℝ → ℝ → ℝ × ℝ), 0 < r ∧
      (∀ t ∈ Icc (-T) T, LipschitzOnWith K (speed p t) (Metric.closedBall 0 r) ∧
        ContDiffAt ℝ 1 (Function.uncurry (speed p)) (t,0)) ∧
      ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), u z 0 = z ∧ ∀ t ∈ Icc (-T) T,
        u z t ∈ Metric.closedBall (0 : ℝ × ℝ) r ∧
        HasDerivAt (u z) (speed p t (u z t)) t ∧
        0 < 1+(u z t).1 ∧ 1/2 < angular t (target p (position t (u z t).1 (u z t).2)) := by
  classical
  obtain ⟨r,K,hr,htube⟩ := velocity_tube hh hp (T+1)
  rw [show -(T+1) = -T-1 by ring] at htube
  have hsub : Icc (-T) T ⊆ Icc (-T-1) (T+1) := Icc_subset_Icc (by linarith) (by linarith)
  have hc : ∀ z ∈ Metric.closedBall (0 : ℝ × ℝ) r,
      ContinuousOn (fun t => speed p t z) (Icc (-T-1) (T+1)) := by
    intro z hz t ht
    have h := ((htube t ht).2 z hz).2.2.continuousAt
    exact (h.comp (f := fun t : ℝ => (t,z))
      (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt
  have hs := TubeFlow.small_trajectories hT hr (fun t _ => velocity_zero hp t) hc
    (K := K) (fun t ht => (htube t ht).1)
  let good (z : ℝ × ℝ) (v : ℝ → ℝ × ℝ) := v 0 = z ∧ ∀ t ∈ Icc (-T) T,
    ‖v t‖ ≤ r ∧ HasDerivAt v (speed p t (v t)) t
  let u (z : ℝ × ℝ) := if h : ∃ v, good z v then h.choose else 0
  refine ⟨r,K,u,hr,fun t ht => ⟨(htube t (hsub ht)).1,
    ((htube t (hsub ht)).2 0 (Metric.mem_closedBall_self hr.le)).2.2⟩,?_⟩
  filter_upwards [hs] with z hz
  have hu : good z (u z) := by
    change ∃ v, good z v at hz
    rw [show u z = hz.choose from dite_eq_left hz]
    exact hz.choose_spec
  refine ⟨hu.1,?_⟩
  intro t ht
  have hb : u z t ∈ Metric.closedBall (0 : ℝ × ℝ) r := by simpa using (hu.2 t ht).1
  obtain ⟨hR,hB,_⟩ := (htube t (hsub ht)).2 _ hb
  exact ⟨hb,(hu.2 t ht).2,hR,hB⟩

end PlasmaLean.Circular.Axis
