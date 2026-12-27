/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnInterfaces
import TauCeti.MeasureTheory.Integral.Bochner.Lp

/-! # Jointly measurable, pointwise bounded representatives of the planar physical source -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Metric
open Flight Flight.Species Rel.Transfer Kernel.Local.Reaction Planar
open scoped ENNReal

variable {C L T : ℝ} {g : Fin 6 → ℝ × ℝ → Space → ℝ}
  {u₀ : ℝ → Cell} {P : Parameters}

/-- The planar kinetic bounds supply a measurable map to the six-species L¹ space. -/
theorem measured_cells (b : Kinetic.PhaseBox C g) (L : ℝ) (σ : Measure (ℝ × ℝ)) :
    AEStronglyMeasurable (cellsOf L g) σ := by
  apply RegionalLimit.of_joint (f:=fun i z => (closedBall (0:Space) L).indicator (g i z))
  · intro i
    exact ((b i).1.indicator (measurableSet_closedBall.preimage measurable_snd))
  intro i
  refine Eventually.of_forall fun z => ?_
  filter_upwards [species_ae (b.data z L) i] with p e
  rw [e,crop]
  by_cases h : p ∈ closedBall (0:Space) L
  · rw [indicator_of_mem (show (i,p) ∈ allSlots L from ⟨mem_univ _,h⟩),indicator_of_mem h]
  rw [indicator_of_notMem (show (i,p) ∉ allSlots L from fun l => h l.2),indicator_of_notMem h]

/-- A continuous map into L¹ agrees on packed cells with the exact unshifted source. -/
theorem raw_continuous (P : Parameters) (C L : ℝ) (d : Calibrated) (pc : 0 ≤ C) :
    ∃ F : Cell → Cell, Continuous F ∧ ∀ u, Kinetic.Packed P C L u →
      ⇑(F u) =ᵐ[Species.μ] rawLaw d P u := by
  let s := Sensors.radial C pc (max L (Collision.A+7000)) (le_max_right _ _)
  let G := combined P (s.theta d) (s.gain d P) 0
  let c := P.loss + Sensors.shift P
  obtain ⟨_,_,⟨a⟩⟩ := Mild.reaction_term P (s.theta d) 0
  have k : Continuous G := ((a.add (s.term d P 0)).lip 0).continuous
  refine ⟨fun u => G u - c • u,k.sub (continuous_id.const_smul c),?_⟩
  intro u h
  have j : ∀ᵐ y ∂Species.μ, s.v.χ y.2 * u y = u y := by
    filter_upwards [h.support] with y hy
    by_cases l : y.2 ∈ closedBall (0:Space) L
    · exact congrArg (fun r => r*u y) (Window.outer_plateau C pc _ y.2
        ((mem_closedBall_zero_iff.mp l).trans (le_max_left L (Collision.A+7000)))) |>.trans
        (one_mul _)
    simp [hy l]
  filter_upwards [Lp.coeFn_sub (G u) (c • u),Lp.coeFn_smul c u,
    combined_eq P (s.theta d) (Sensors.shift P) h.fuel (s.gain d P) 0,
    s.law_eq d P 0 h.box,s.raw_eq d P h.box h.fuel rfl j] with y i l m n r
  rw [i,Pi.sub_apply,l,Pi.smul_apply,smul_eq_mul]
  exact m.trans (n.trans r)

/-- Normalize first to avoid assuming spatial decay, then choose a jointly
measurable version under an equivalent finite spacetime measure. -/
theorem joint_cell {σ : Measure (ℝ × ℝ)} [SFinite σ] {F : ℝ × ℝ → Cell}
    (m : AEStronglyMeasurable F σ) :
    ∃ X : ℝ × ℝ → Species.Momentum → ℝ, Measurable (Function.uncurry X) ∧
      ∀ᵐ z ∂σ, ⇑(F z) =ᵐ[Species.μ] X z := by
  obtain ⟨τ,_,a,b⟩ := exists_isFiniteMeasure_absolutelyContinuous σ
  let k := fun z => 1 + ‖F z‖
  have km : AEStronglyMeasurable k σ := aestronglyMeasurable_const.add m.norm
  have kp (z) : 0 < k z := by unfold k; positivity
  let A := fun z => (k z)⁻¹ • F z
  have h : Integrable A τ := by
    refine Integrable.of_bound ((km.aemeasurable.inv.aestronglyMeasurable.smul m).mono_ac b) 1 (Eventually.of_forall fun z => ?_)
    change ‖(k z)⁻¹ • F z‖ ≤ 1
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (kp z)).le,inv_mul_le_iff₀ (kp z),mul_one]
    exact le_add_of_nonneg_left one_pos.le
  obtain ⟨X,mx,ex,_⟩ := h.exists_integral_Lp_representative (Or.inl ENNReal.one_ne_top)
  refine ⟨fun z y => km.mk k z * X z y,
    (km.stronglyMeasurable_mk.measurable.comp measurable_fst).mul mx.measurable,?_⟩
  filter_upwards [a.ae_le ex, km.ae_eq_mk] with z i j
  filter_upwards [i,Lp.coeFn_smul (k z)⁻¹ (F z)] with y e l
  rw [← j,← e,show A z = (k z)⁻¹ • F z from rfl,l,Pi.smul_apply,smul_eq_mul,
    mul_inv_cancel_left₀ (kp z).ne']

/-- Representatives for the signed source in all six kinetic equations. -/
structure SourceRep (T L : ℝ) (d : Calibrated) (P : Parameters)
    (g : Fin 6 → ℝ × ℝ → Space → ℝ)
    (Q : Fin 6 → ℝ × ℝ → Space → ℝ) : Prop where
  meas : ∀ i, Measurable (Function.uncurry (Q i))
  bound : ∃ N : ℝ, 0 ≤ N ∧ ∀ i z p, ‖Q i z p‖ ≤ N
  support : ∃ R ≥ L, ∀ i z p, p ∉ closedBall (0:Space) R → Q i z p = 0
  eq : ∀ᵐ z ∂Planar.slab T, ∀ i, ∀ᵐ p, Q i z p = rawLaw d P (cellsOf L g z) (i,p)

theorem source_rep (b : Kinetic.Bounds T C L P u₀ g) (d : Calibrated) :
    ∃ Q, SourceRep T L d P g Q := by
  have pc := ((b.phase 0).2 0 0).1.trans ((b.phase 0).2 0 0).2
  obtain ⟨R,l,s⟩ := Kinetic.raw_support P C L pc d
  obtain ⟨N,pn,n⟩ := raw_amplitude P C L d pc
  obtain ⟨F,c,e⟩ := raw_continuous P C L d pc
  have : SFinite (Planar.slab T) := by unfold Planar.slab; infer_instance
  obtain ⟨X,mx,ex⟩ := joint_cell (c.comp_aestronglyMeasurable
    (measured_cells b.phase L (Planar.slab T)))
  let Q (i : Fin 6) (z : ℝ × ℝ) := (closedBall (0:Space) R).indicator
    (fun p => max (-N) (min N (X z (i,p))))
  refine ⟨Q,fun i => ?_,⟨N,pn,?_⟩,⟨R,l,fun i z p a => indicator_of_notMem a _⟩,?_⟩
  · have m : Measurable (fun z : (ℝ × ℝ) × Space => X z.1 (i,z.2)) :=
      mx.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    exact (measurable_const.max (measurable_const.min m)).indicator
      (measurableSet_closedBall.preimage measurable_snd)
  · intro i z p
    unfold Q
    by_cases a : p ∈ closedBall (0:Space) R
    · rw [indicator_of_mem a,Real.norm_eq_abs,abs_le]
      exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
    rwa [indicator_of_notMem a,norm_zero]
  filter_upwards [b.packed,ex] with z a j
  intro i
  filter_upwards [species_ae (j.symm.trans (e _ a)) i,
    species_ae (s _ a) i, species_ae (n _ a) i] with p y o k
  unfold Q
  by_cases h : p ∈ closedBall (0:Space) R
  · rw [indicator_of_mem h,y]
    rw [Real.norm_eq_abs,abs_le] at k
    rw [min_eq_right k.2,max_eq_right k.1]
  exact (indicator_of_notMem h _).trans (o h).symm

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
