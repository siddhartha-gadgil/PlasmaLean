/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnReactionActual
public import PlasmaLean.Design.CircularMovingGraphRelReactionShell
/-! # Joint representatives of both gated daughter populations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff
open Planar Flight Flight.Species Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer
open scoped NNReal


namespace Direct
open Change.Variation

variable {C L T : ℝ} {P : Parameters} {d : Calibrated}
    {g Q : Fin 6 → ℝ × ℝ → Space → ℝ}

def births (P : Parameters) (θ : Cell → ℝ) (u : Cell) : Cell :=
  θ u • (outlet_alpha.slot P (Or.inl rfl) 4 u +
    outlet_neutron.slot P (Or.inl rfl) 5 u)

theorem births_cont (P : Parameters) {θ : Cell → ℝ} (c : Continuous θ) :
    Continuous (births P θ) := by
  obtain ⟨_,a⟩ := outlet_alpha.slot_lip P (p:=1) (Or.inl rfl) 4
  obtain ⟨_,b⟩ := outlet_neutron.slot_lip P (p:=1) (Or.inl rfl) 5
  exact c.smul (a.continuous.add b.continuous)

theorem birth_control (P : Parameters) (d : Calibrated) (C L : ℝ) (pc : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ H : Cell → Cell, Continuous H ∧
      ∀ u, Kinetic.Packed P C L u → ∀ i, ∀ᵐ x, H u (i,x) = birth d P i u x ∧
        ‖H u (i,x)‖ ≤ B ∧ (‖x‖ ∉ Ioo (110000:ℝ) 215000 → H u (i,x) = 0) := by
  let s := Sensors.radial C pc (max L (Collision.A+7000)) (le_max_right _ _)
  let θ := (s.theta d).value 0
  obtain ⟨A,a,l⟩ := outlet_alpha.box P
  obtain ⟨D,b,n⟩ := outlet_neutron.box P
  refine ⟨A+D,add_nonneg a b,births P θ,births_cont P ((s.theta d).lip 0).continuous,?_⟩
  intro u h i
  have gate_eq : θ u = rawGate d u := by
    rw [show θ u = _ from s.v.physicalGate_eq d 0 h.box]
    apply s.raw_gate d h.box
    filter_upwards [h.support] with y hy
    by_cases l : y.2 ∈ closedBall (0:Space) L
    · exact congrArg (fun r => r*u y) (Window.outer_plateau C pc _ y.2
        ((mem_closedBall_zero_iff.mp l).trans (le_max_left L (Collision.A+7000)))) |>.trans
        (one_mul _)
    simp [hy l]
  have j := physical_fuels P h.fuel le_rfl
  have e : ∀ᵐ y ∂μ, births P θ u y = θ u *
      (place 4 (Reaction.density P alpha u) y + place 5 (Reaction.density P neutron u) y) := by
    let v := outlet_alpha.slot P (p:=1) (Or.inl rfl) 4 u
    let w := outlet_neutron.slot P (p:=1) (Or.inl rfl) 5 u
    filter_upwards [Lp.coeFn_smul (θ u) (v+w),Lp.coeFn_add v w,
      outlet_alpha.slot_ae P (Or.inl rfl) 4 u,outlet_neutron.slot_ae P (Or.inl rfl) 5 u]
      with y k t p q
    change (θ u • (v+w)) y = _
    rw [k,Pi.smul_apply,smul_eq_mul,t,Pi.add_apply]
    exact congrArg (θ u * ·) (congrArg₂ (· + ·) p q)
  filter_upwards [species_ae e i,j.birth heliumChart channels.1,j.birth neutronChart channels.2,
    l u,n u,birth_annulus P u] with x k t v m r off
  rw [k]
  refine ⟨?_,?_,?_⟩
  · simp only [birth,gate_eq,place,t,v]
  · rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (show ‖θ u‖ ≤ 1 from by
      have h := (s.theta d).bound 0 u
      exact (Real.norm_of_nonneg h.1).le.trans h.2)).trans
    apply (norm_add_le _ _).trans
    apply add_le_add
    · simp only [place]
      split
      · exact (Real.norm_of_nonneg m.1).le.trans m.2
      rwa [norm_zero]
    simp only [place]
    split
    · exact (Real.norm_of_nonneg r.1).le.trans r.2
    rwa [norm_zero]
  intro y
  simp [place,(off y).1,(off y).2]

/-- One measurable representative on the full slab. Both the compact
support and the bound are pointwise, including exceptional cells. -/
theorem birth_rep {u₀ : ℝ → Cell} (a : Kinetic.Bounds T C L P u₀ g) (d : Calibrated) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ J : Fin 6 → ℝ × ℝ → Space → ℝ,
      (∀ i, Measurable (Function.uncurry (J i))) ∧
      (∀ t i, Slot 215000 B (slice (J i) t)) ∧
      (∀ᵐ z ∂Planar.slab T, ∀ i, ∀ᵐ x, J i z x = birth d P i (cellsOf L g z) x) := by
  have pc := ((a.phase 0).2 0 0).1.trans ((a.phase 0).2 0 0).2
  obtain ⟨B,p,H,c,e⟩ := birth_control P d C L pc
  have : SFinite (Planar.slab T) := by unfold Planar.slab; infer_instance
  obtain ⟨X,mx,ex⟩ := joint_cell (c.comp_aestronglyMeasurable
    (measured_cells a.phase L (Planar.slab T)))
  let A := {x : Space | ‖x‖ ∈ Ioo (110000:ℝ) 215000}
  have b : MeasurableSet A := measurable_norm measurableSet_Ioo
  let J (i : Fin 6) (z : ℝ × ℝ) := A.indicator (fun x => max (-B) (min B (X z (i,x))))
  have j (i : Fin 6) : Measurable (Function.uncurry (J i)) := by
    have m : Measurable (fun z : (ℝ × ℝ) × Space => X z.1 (i,z.2)) :=
      mx.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    exact (measurable_const.max (measurable_const.min m)).indicator
      (b.preimage measurable_snd)
  refine ⟨B,p,J,j,?_,?_⟩
  · intro t i
    refine ⟨(slice_meas (j i)).of_uncurry_left,?_,?_⟩
    · intro y
      unfold slice J
      by_cases h : y.2 ∈ A
      · rw [indicator_of_mem h,Real.norm_eq_abs,abs_le]
        exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
      rwa [indicator_of_notMem h,norm_zero]
    intro y h
    unfold slice J
    rw [indicator_of_notMem (show y.2 ∉ A from fun l => h.not_ge l.2.le)]
  filter_upwards [a.packed,ex] with z h y
  intro i
  filter_upwards [species_ae y i,e _ h i] with x v k
  unfold J
  rw [← k.1]
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx,← v]
    have r := k.2.1
    rw [Real.norm_eq_abs,abs_le] at r
    rw [min_eq_right r.2,max_eq_right r.1]
  rw [indicator_of_notMem hx,k.2.2 hx]

variable {e M P₀ D Z : ℝ} {angle : Fin 6 → ℝ → ℝ}
    {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P₀ D Z L d P angle H l r₀)

theorem realized_birth :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∃ J : Fin 6 → Y → ℝ,
      (∀ i, Slot 215000 B (J i)) ∧
      ∀ i, ∀ᵐ z, ∀ᵐ x, J i (z,x) = birth d P i (cellsOf L (linePhase r.b r.g) (t,z)) x := by
  obtain ⟨B,p,J,_,s,j⟩ := birth_rep r.solution.bounds d
  refine ⟨B,p,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod j] with t h
  exact ⟨fun i => slice (J i) t,s t,fun i => h.mono fun _ y => y i⟩

end Direct
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
