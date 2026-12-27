/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCrossed

/-! # Compactly supported test functions on killed flights -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Flights

open Set Filter Topology Fields MeasureTheory Liouville
open scoped Classical

variable {G : Vec3 → Vec3} {k : ℝ} {φ : ℝ → Phase → Phase}
  {U : Set Space} {ψ : Space → ℝ}

def weakLeg (φ : ℝ → Phase → Phase) (U : Set Space) (ψ : Space → ℝ)
    (z : Phase) (t : ℝ) : ℝ :=
  if z ∈ survival φ U t then ψ (loc (φ t z)) else 0

def weakFlux (φ : ℝ → Phase → Phase) (U : Set Space) (ψ : Space → ℝ)
    (z : Phase) (t : ℝ) : ℝ :=
  if z ∈ survival φ U t then fderiv ℝ ψ (loc (φ t z)) (vel (φ t z)) else 0

private theorem loc_deriv (f : ReversibleFlow k G φ) (z : Phase) (r : ℝ) :
    HasDerivAt (fun a => loc (φ a z)) (vel (φ r z)) r := by
  let e : Vec3 ≃L[ℝ] Space := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  exact e.hasFDerivAt.comp_hasDerivAt r (projected (x := fun a => φ a z) (f.ode z r)).1

/-- Near a first contact the observable and its derivative already vanish.
Away from contact the killing decision is locally constant. -/
private theorem weak_local (f : ReversibleFlow k G φ) (op : IsOpen U)
    (su : tsupport ψ ⊆ U) (z : Phase) (t : ℝ) :
    (∀ᶠ s in 𝓝 t, z ∈ survival φ U s) ∨
      (∀ᶠ s in 𝓝 t, weakLeg φ U ψ z s = 0 ∧ weakFlux φ U ψ z s = 0) := by
  have c : Continuous (fun a => loc (φ a z)) :=
    continuous_iff_continuousAt.mpr fun a => (loc_deriv f z a).continuousAt
  by_cases inn : loc (φ t z) ∈ U
  · by_cases good : z ∈ survival φ U t
    · left
      obtain ⟨ε,pos,ball⟩ := Metric.mem_nhds_iff.mp ((op.preimage c).mem_nhds inn)
      filter_upwards [Metric.ball_mem_nhds t pos] with s hs
      intro a ha
      rcases le_or_gt a t with le|lt
      · exact good a ⟨ha.1,le⟩
      · apply ball
        rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr lt)]
        rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr (lt.trans_le ha.2))] at hs
        exact lt_of_le_of_lt (sub_le_sub_right ha.2 _) hs
    · right
      change ¬∀ a ∈ Icc 0 t, loc (φ a z) ∈ U at good
      push Not at good
      obtain ⟨a,ha,bad⟩ := good
      have lt : a < t := ha.2.lt_of_ne (by rintro rfl; exact bad inn)
      filter_upwards [lt_mem_nhds lt] with s hs
      have no : z ∉ survival φ U s := fun yes => bad (yes a ⟨ha.1,le_of_lt hs⟩)
      simp [weakLeg,weakFlux,no]
  · right
    have n : loc (φ t z) ∉ tsupport ψ := mt (@su _) inn
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.preimage c |>.mem_nhds n] with s hs
    have no : loc (φ s z) ∉ tsupport ψ := hs
    have d := (notMem_tsupport_iff_eventuallyEq.mp no).fderiv_eq (𝕜 := ℝ)
    simp [weakLeg,weakFlux,image_eq_zero_of_notMem_tsupport no,d,Pi.zero_def]

theorem weak_deriv (f : ReversibleFlow k G φ) (op : IsOpen U)
    (cψ : ContDiff ℝ 1 ψ) (su : tsupport ψ ⊆ U) (z : Phase) (t : ℝ) :
    HasDerivAt (weakLeg φ U ψ z) (weakFlux φ U ψ z t) t := by
  rcases weak_local f op su z t with m|m
  · have e : weakLeg φ U ψ z =ᶠ[𝓝 t] fun s => ψ (loc (φ s z)) :=
      m.mono fun s hs => ite_eq_left hs
    rw [weakFlux,ite_eq_left m.self_of_nhds]
    exact (((cψ.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt
      t (loc_deriv f z t)).congr_of_eventuallyEq e
  · rw [m.self_of_nhds.2]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (m.mono fun _ h => h.1)

theorem weak_deriv_zero (f : ReversibleFlow k G φ) (op : IsOpen U)
    (cψ : ContDiff ℝ 1 ψ) (su : tsupport ψ ⊆ U) (z : Phase) :
    HasDerivWithinAt (weakLeg φ U ψ z) (weakFlux φ U ψ z 0) (Ici 0) 0 :=
  (weak_deriv f op cψ su z 0).hasDerivWithinAt

theorem weak_flux_continuous (f : ReversibleFlow k G φ) (op : IsOpen U)
    (cψ : ContDiff ℝ 1 ψ) (su : tsupport ψ ⊆ U) (z : Phase) :
    Continuous (weakFlux φ U ψ z) := by
  have cv : Continuous vel := by
    unfold vel Liouville.velocity
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> exact continuous_apply _
  have v : Continuous (fun s => vel (φ s z)) :=
    cv.comp (f.joint.comp (continuous_id.prodMk continuous_const))
  have x : Continuous (fun a => loc (φ a z)) :=
    continuous_iff_continuousAt.mpr fun a => (loc_deriv f z a).continuousAt
  rw [continuous_iff_continuousAt]
  intro t
  rcases weak_local f op su z t with m|m
  · have e : weakFlux φ U ψ z =ᶠ[𝓝 t]
        fun s => fderiv ℝ ψ (loc (φ s z)) (vel (φ s z)) :=
      m.mono fun s hs => ite_eq_left hs
    exact (((cψ.continuous_fderiv one_ne_zero).comp x).clm_apply v).continuousAt.congr e.symm
  · have e : weakFlux φ U ψ z =ᶠ[𝓝 t] fun _ => 0 := m.mono fun _ h => h.2
    exact continuousAt_const.congr e.symm

theorem weak_leg_zero (f : ReversibleFlow k G φ) (su : tsupport ψ ⊆ U) (z : Phase) :
    weakLeg φ U ψ z 0 = ψ (loc z) := by
  rw [weakLeg,f.start]
  split
  · rfl
  · rename_i bad
    symm
    refine image_eq_zero_of_notMem_tsupport fun m => bad ?_
    intro s hs
    rw [le_antisymm hs.2 hs.1,f.start]
    exact su m

theorem weak_ftc (f : ReversibleFlow k G φ) (op : IsOpen U)
    (cψ : ContDiff ℝ 1 ψ) (su : tsupport ψ ⊆ U) (z : Phase) (T : ℝ) :
    (∫ t in (0 : ℝ)..T, weakFlux φ U ψ z t) = weakLeg φ U ψ z T - ψ (loc z) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => weak_deriv f op cψ su z t)
    ((weak_flux_continuous f op cψ su z).intervalIntegrable 0 T),weak_leg_zero f su]

end PlasmaLean.Circular.Construction.Flow.Persist.Flights
