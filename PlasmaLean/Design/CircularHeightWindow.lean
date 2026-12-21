/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularReference

/-! # Localizing the normalized state by a position and pitch window -/

public section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} {g : Flow p π} {θ : ℝ} (D : PhaseData g θ)

include D in
theorem height_window (hh : IsHarmonic p) (hp : Seed.Fits p) {U : Set (Euclid3 × ℝ)}
    (hu : U ∈ 𝓝 (circle θ,(0:ℝ))) :
    ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧ δ < (2-cos θ)⁻¹ ∧
      ∀ y : Euclid3 × ℝ, dist y.1 (circle θ) ≤ R → 0 < hamiltonian p y →
        |(hamiltonian p y)⁻¹ - (2-cos θ)⁻¹| ≤ δ → y ∈ U := by
  let a := (2-cos θ)⁻¹
  have ap : 0 < a := inv_pos.mpr (by linarith [cos_le_one θ])
  let z := (circle θ,a)
  let v := fun x : Euclid3 × ℝ => √(2*(x.2⁻¹ - ‖target p x.1‖))
  have chart := (D.state_valid hh hp π).self_of_nhds
  rw [D.center_state] at chart
  have vac : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
  have ct : ContinuousAt (target p) (circle θ) :=
    (vac.contDiffOn.contDiffAt (vac.isOpen.mem_nhds chart.1)).continuousAt
  have cv : ContinuousAt v z :=
    (continuousAt_const.mul ((continuousAt_snd.inv₀ ap.ne').sub
      (ct.comp (x := z) (f := Prod.fst) continuousAt_fst).norm)).sqrt
  have vz : v z = 0 := by simp [v,z,a,axis_strength hp]
  have both : ∀ᶠ x in 𝓝 z, (x.1,v x) ∈ U ∧ (x.1,-v x) ∈ U := by
    refine ((continuousAt_fst.prodMk_nhds cv).eventually ?_).and
      ((continuousAt_fst.prodMk_nhds cv.neg).eventually ?_)
    · rw [vz]; exact hu
    · rw [Pi.neg_apply,vz,neg_zero]; exact hu
  obtain ⟨r,hr,sub⟩ := Metric.eventually_nhds_iff.mp both
  refine ⟨r/2,min (r/2) (a/2),by positivity,by positivity,
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self ap),?_⟩
  intro y hy _ h
  let x := (y.1,(hamiltonian p y)⁻¹)
  have hx : dist x z < r := by
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨hy.trans_lt (half_lt_self hr),by
      rw [Real.dist_eq]
      exact (h.trans (min_le_left _ _)).trans_lt (half_lt_self hr)⟩
  have e : v x = |y.2| := by
    simp only [v,x,inv_inv,hamiltonian,add_sub_cancel_left]
    rw [show 2*(y.2^2/2) = y.2^2 by ring,Real.sqrt_sq_eq_abs]
  obtain ⟨pos,neg⟩ := sub hx
  rcases le_total 0 y.2 with hp|hn
  · rw [e,abs_of_nonneg hp] at pos
    exact pos
  · rw [e,abs_of_nonpos hn,neg_neg] at neg
    exact neg

end PlasmaLean.Circular.Construction.Flow.PhaseData
