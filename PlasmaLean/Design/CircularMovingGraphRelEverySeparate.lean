/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEveryGaussRun
public import PlasmaLean.Design.CircularMovingGraphRelOperationLocal

/-! # Compact tests separating kinetic cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open GraphMetric.Cuts Sample
namespace Every

variable {b : Calibrated} {P : Parameters} {rate : Fin 6 → ℝ → ℝ}
    {L R M e t D : ℝ} {g : Fin 6 → Spacetime → Space → ℝ} {x₀ : Total}
    {U : MaxwellGroup.State} {H : Space → Space} {J : ℝ → MaxwellGroup.State}
    {u : ℝ → Space → Cell} {a : Space → ℝ}

structure Sensor where
  i : Fin 6
  h : Space → ℝ
  c : ContDiff ℝ ∞ h
  k : HasCompactSupport h

namespace Sensor

variable (d : Sensor)

def weight (y : Species.Momentum) := if y.1 = d.i then d.h y.2 else 0
def read (v : Cell) := integralTest d.weight v

theorem bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖d.weight y‖ ≤ C := by
  obtain ⟨C,b⟩ := d.k.exists_bound_of_continuous d.c.continuous
  refine ⟨|C|,abs_nonneg _,fun y => ?_⟩
  unfold weight
  split
  · exact (b _).trans (le_abs_self _)
  simp

theorem meas : Measurable d.weight :=
  measurable_from_prod_countable_right fun i => by
    by_cases h : i = d.i
    · simpa [weight,h] using d.c.continuous.measurable
    simp [weight,h,measurable_const]

theorem cont : Continuous d.read := by
  obtain ⟨_,p,b⟩ := d.bounded
  exact (integralTest_lip d.meas p b).continuous

theorem read_eq (v : Cell) : d.read v = ∫ p, d.h p • v (d.i,p) := by
  obtain ⟨_,_,b⟩ := d.bounded
  have n := (L1.integrable_coeFn v).mul_bdd d.meas.aestronglyMeasurable (ae_of_all _ b)
  rw [read,integralTest,integral_prod _ n,integral_count,Finset.sum_eq_single d.i]
  · simp [weight,mul_comm]
  · intro i _ h
    simp [weight,h]
  simp

theorem test (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) :
    ∃ φ, Test φ ∧ (∀ i, ContDiff ℝ 2 (φ i)) ∧ ∀ t ∈ Icc (0:ℝ) 10, ∀ x v,
      integralTest (cellTest φ (WithLp.toLp 2 (t,x))) v = a x * d.read v := by
  obtain ⟨R,h⟩ := d.k.isCompact.isBounded.subset_ball 0
  obtain ⟨k,j⟩ := Spatial.select_test R d.i ca ka d.c
  refine ⟨_,k,j,fun t ht x v => ?_⟩
  rw [read,integralTest,integralTest,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  change v y * Spatial.select R d.i a d.h y.1 (t,x,y.2) = _
  by_cases e : y.1 = d.i
  · rw [e]
    by_cases z : y.2 ∈ ball (0:Space) R
    · rw [(Spatial.select_local (i:=d.i) (a:=a) (h:=d.h) ht x z).eq_of_nhds]
      simp only [weight,ite_eq_left e]; ring
    simp [Spatial.select,weight,e,image_eq_zero_of_notMem_tsupport (mt (@h _) z)]
  simp [Spatial.select,weight,e]

end Sensor

theorem separate {X : Type} [MeasurableSpace X] {σ : Measure X} {f g : X → Cell}
    (h : ∀ d : Sensor, ∀ᵐ x ∂σ, d.read (f x) = d.read (g x)) : f =ᵐ[σ] g := by
  let : Fact ((1:ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  let : IsSeparable Species.μ := instIsSeparableOfCountablyGeneratedOfSFinite _
  have : SecondCountableTopology Cell := inferInstance
  let S := fun d : Sensor => {z : Cell × Cell | d.read z.1 ≠ d.read z.2}
  obtain ⟨A,c,a⟩ := TopologicalSpace.isOpen_iUnion_countable S fun d =>
    isOpen_ne_fun (d.cont.comp continuous_fst) (d.cont.comp continuous_snd)
  filter_upwards [ae_ball_iff c |>.mpr fun d _ => h d] with x e
  have l (d : Sensor) : d.read (f x) = d.read (g x) := by
    by_contra j
    have y : (f x,g x) ∈ ⋃ d, S d := mem_iUnion.mpr ⟨d,j⟩
    rw [← a] at y
    obtain ⟨r,b,k⟩ := mem_iUnion₂.mp y
    exact k (e r b)
  apply Lp.ext
  apply all_species_ae
  intro i
  apply ae_eq_of_integral_contDiff_smul_eq
    (Measure.ae_count_iff.mp (L1.integrable_coeFn (f x)).prod_right_ae i).locallyIntegrable
    (Measure.ae_count_iff.mp (L1.integrable_coeFn (g x)).prod_right_ae i).locallyIntegrable
  intro φ c k
  simpa only [Sensor.read_eq] using l ⟨i,φ,c,k⟩

end Every
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
