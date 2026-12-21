/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTimedArc

/-! # Physical time from an interior phase to the next section -/

public section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} {g : Flow p π} {θ : ℝ} (D : PhaseData g θ)

theorem partial_arc {ε b δ : ℝ} {z : ℝ → Plane} {P : (Euclid3 × ℝ) → (Euclid3 × ℝ) → Prop}
    {l : ℝ} (hl : l ∈ Ioo 0 (2*π)) (hd : 0 < δ) (cw : ContinuousOn (fun u => D.clock ε (u,b,z u)) (Icc l (2*π)))
    (step : ∀ u ∈ Icc l (2*π), let x := (u,b,z u)
      δ ≤ D.clock ε x ∧ HasDerivAt z (D.drift ε x) u ∧ DifferentiableAt ℝ D.state x ∧
        P (D.state x) ((D.clock ε x)⁻¹ • fderiv ℝ D.state x (D.direction ε x))) :
    ∃ T : ℝ, 0 < T ∧ ∃ γ : ℝ → Euclid3 × ℝ, γ 0 = D.state (l,b,z l) ∧
      γ T = D.state (0,b,z (2*π)) ∧ ∀ t ∈ Icc 0 T, ∃ v, HasDerivAt γ v t ∧ P (γ t) v := by
  let c := (2*π-l)/(2*π)
  have cp : 0 < c := div_pos (sub_pos.mpr hl.2) two_pi_pos
  let A := fun u => l + c*u
  have a0 : A 0 = l := by simp [A]
  have aT : A (2*π) = 2*π := by
    unfold A c
    rw [div_mul_cancel₀ _ two_pi_pos.ne',add_sub_cancel]
  have mem : MapsTo A (Icc 0 (2*π)) (Icc l (2*π)) := by
    intro u h
    have m : Monotone A := fun x y hxy => add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy cp.le)
    exact ⟨a0.ge.trans (m h.1),(m h.2).trans aT.le⟩
  let W := fun u => D.clock ε (u,b,z u)
  have ca : Continuous A := by unfold A; fun_prop
  have C : ContinuousOn (fun u => c * W (A u)) (Icc 0 (2*π)) :=
    continuousOn_const.mul (cw.comp ca.continuousOn mem)
  have h : ∀ u ∈ Icc 0 (2*π), c*δ ≤ c * W (A u) :=
    fun _ hu => mul_le_mul_of_nonneg_left (step _ (mem hu)).1 cp.le
  obtain ⟨lower,U,u0,uT,du⟩ := arc_time (mul_pos cp hd) C h
  let X := fun u => (u,b,z u)
  refine ⟨_,(mul_pos two_pi_pos (mul_pos cp hd)).trans_le lower,D.state ∘ X ∘ A ∘ U,?_,?_,?_⟩
  · simp only [Function.comp_apply,u0,a0,X]
  · simp only [Function.comp_apply,uT,aT,X,D.state_periodic]
  intro t ht
  obtain ⟨m,d⟩ := du t ht
  have da : HasDerivAt A c (U t) := by
    simpa only [mul_one] using! (((hasDerivAt_id' (U t)).const_mul c).const_add l)
  have dt : HasDerivAt (A ∘ U) (W (A (U t)))⁻¹ t := by
    have e := da.comp t d
    rw [mul_inv_rev,mul_left_comm,mul_inv_cancel₀ cp.ne',mul_one] at e
    exact e
  obtain ⟨_,dz,ds,hp⟩ := step _ (mem m)
  have dx : HasDerivAt X (D.direction ε (X (A (U t)))) (A (U t)) :=
    (hasDerivAt_id' _).prodMk ((hasDerivAt_const _ b).prodMk dz)
  exact ⟨_,(ds.hasFDerivAt.comp_hasDerivAt (f := X) _ dx).scomp (h := A ∘ U) (g₁ := D.state ∘ X) t dt,hp⟩

end PlasmaLean.Circular.Construction.Flow.PhaseData
