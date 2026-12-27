/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoLaw
public import PlasmaLean.Design.CircularMovingGraphRelColumnFrontEstimate

/-! # Removing the fixed-width errors in the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {R U σ : ℝ} {G : ℝ × Space → ℝ}

def actual (i : Fin 6) (y : Front.Phase) := chargeForce r i y.1 y.2

theorem actual_ae (i : Fin 6) (R : ℝ) :
    actual r i =ᵐ[Front.region T R] field r i := by
  unfold Front.region
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (signal_eq r)] with y h
  unfold actual chargeForce
  rw [h.1,h.2]
  rfl

theorem physical_law {i : Fin 6} {A J : ℝ} {F : Front.Phase → ℝ}
    (k : Front.Kato T R A J i (field r i) F) : Front.Kato T R A J i (actual r i) F := by
  intro φ p q z ρ m n h
  obtain ⟨i₁,i₂⟩ := k φ p q z ρ m n h
  have g : Front.integrand i (actual r i) F φ ρ =ᵐ[Front.region T R]
      Front.integrand i (field r i) F φ ρ := by
    filter_upwards [actual_ae r i R] with y hy
    simp only [Front.integrand,hy]
  exact ⟨i₁.congr g.symm,(integral_congr_ae g).trans_le i₂⟩

theorem rawD_meas (i : Fin 6) (g : Continuous G) : Measurable (rawD r i (reference G)) := by
  have a := (density_meas r.solution.bounds.phase i L)
  exact continuous_abs.measurable.comp
    (a.sub (g.measurable.comp (measurable_fst.fst.prodMk measurable_snd)))

theorem sector (i : Fin 6) (g : Continuous G)
    (side : ∀ᵐ z ∂Planar.slab T, z.1 < σ*z.2 → σ*z.2 < Z-z.1 →
      ∀ᵐ p, cellsOf L (linePhase r.b r.g) z (i,p) = G (z.1,p)) (R : ℝ) :
    ∀ᵐ y ∂Front.region T R, y.1.1 < σ*y.1.2 → σ*y.1.2 < Z-y.1.1 →
      rawD r i (reference G) y = 0 := by
  unfold Front.region
  apply (Measure.ae_prod_iff_ae_ae _).mpr
  · filter_upwards [side] with z hz
    apply ae_restrict_of_ae
    by_cases h : z.1 < σ*z.2 ∧ σ*z.2 < Z-z.1
    · filter_upwards [hz h.1 h.2,density_slot r.solution.bounds.phase i L z] with x a b _ _
      exact abs_eq_zero.mpr (sub_eq_zero.mpr (b.symm.trans a))
    exact Eventually.of_forall fun _ l v => (h ⟨l,v⟩).elim
  · have a : MeasurableSet {y : Front.Phase | y.1.1 < σ*y.1.2} :=
      (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
    have b : MeasurableSet {y : Front.Phase | σ*y.1.2 < Z-y.1.1} :=
      (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
    simp only [imp_iff_not_or]
    exact a.compl.union (b.compl.union ((rawD_meas r i g)
      (measurableSet_singleton 0)))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
