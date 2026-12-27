/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnSourceRep
public import PlasmaLean.Design.CircularMovingGraphRelProductLimitSpatial
public import PlasmaLean.Design.CircularMovingGraphRelProductLimitPulse
import TauCeti.MeasureTheory.Integral.Bochner.Lp

/-! # Signed physical source in the approximating kinetic evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Transfer Kernel.Local.Reaction Column.Change
open Average (Spacetime)
open scoped ENNReal

variable {T A L M N W : ℝ} {s : Sensors} {P : Parameters} {b : Calibrated}
    {f : ℝ → Total} {q : Fin 6 → ℝ} {F : Fin 6 → Spacetime → Space → ℝ}


theorem on_ball (mf : ∀ i, Measurable (Function.uncurry (F i)))
    (rep : ∀ i, Represents A i f (Function.uncurry (F i)))
    (box : ∀ t ∈ Icc 0 A, Box s.v.M (f t))
    (fuel : ∀ t ∈ Icc 0 A, Capped fuels P.A (f t)) :
    ∀ᵐ z ∂volume.restrict (Pulse.slab A), OnBall P s L (fun i => F i z) := by
  have k : MeasurableSet (Pulse.slab A) :=
    measurableSet_Ioo.preimage (WithLp.continuous_fst 2 ℝ Space).measurable
  have h (i : Fin 6) : ∀ᵐ z ∂volume.restrict (Pulse.slab A), ∀ᵐ p ∂Average.ν L,
      F i z p ∈ Icc 0 s.v.M := by
    apply Measure.ae_ae_of_ae_prod (p:=fun z => F i z.1 z.2 ∈ Icc 0 s.v.M)
    apply representative_ceiling (rep i) (mf i) _ k Subset.rfl L
    intro t ht
    exact (Measure.ae_ae_of_ae_prod (box t ht)).mono fun _ b => species_ae b i
  have g (i : Fin 6) : ∀ᵐ z ∂volume.restrict (Pulse.slab A), i ∈ fuels →
      ∀ᵐ p ∂Average.ν L, F i z p ∈ Icc 0 P.A := by
    by_cases a : i ∈ fuels
    · suffices w : ∀ᵐ z ∂(volume.restrict (Pulse.slab A)).prod (Average.ν L),
          F i z.1 z.2 ∈ Icc 0 P.A from
        (Measure.ae_ae_of_ae_prod w).mono fun _ v _ => v
      apply representative_ceiling (rep i) (mf i) _ k Subset.rfl L
      intro t ht
      filter_upwards [Measure.ae_ae_of_ae_prod (fuel t ht)] with x u
      exact (species_ae u i).mono fun _ d => d a
    exact ae_of_all _ fun _ d => (a d).elim
  filter_upwards [ae_all_iff.mpr h,ae_all_iff.mpr g] with x a j
  exact ⟨fun i => (mf i).of_uncurry_left,a,j⟩

theorem cells_meas (mf : ∀ i, Measurable (Function.uncurry (F i)))
    (h : ∀ᵐ z ∂volume.restrict (Pulse.slab A), OnBall P s L (fun i => F i z)) :
    AEStronglyMeasurable (cellsOf L F) (volume.restrict (Pulse.slab A)) := by
  apply RegionalLimit.of_joint (f:=fun i z => (closedBall (0:Space) L).indicator (F i z))
  · intro i
    exact (mf i).indicator (measurableSet_closedBall.preimage measurable_snd)
  intro i
  filter_upwards [h] with z j
  filter_upwards [species_ae j.cell i] with p e
  simp [cellsOf,e,crop,allSlots,indicator]

theorem joint_3d {σ : Measure (Spacetime)} [SFinite σ] {F : Spacetime → Cell}
    (m : AEStronglyMeasurable F σ) :
    ∃ X : Spacetime → Species.Momentum → ℝ, Measurable (Function.uncurry X) ∧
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


end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy
