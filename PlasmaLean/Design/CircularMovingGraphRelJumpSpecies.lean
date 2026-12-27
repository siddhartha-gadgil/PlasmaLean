/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelJumpMoment

/-! # Six angular jumps on phase density spaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.RelJump
open Fields MeasureTheory Set Filter Topology WaveZone Bath
open scoped ENNReal RealInnerProductSpace

def angle (ν : ℝ → ℝ) (δ r : ℝ) := angularStep (ν r) δ

theorem measurable_angle {ν : ℝ → ℝ} (h : Measurable ν) (δ : ℝ) :
    Measurable (angle ν δ) := by
  unfold angle angularStep
  fun_prop

theorem radial_norm (β : ℝ → ℝ) (k : Turn) (x : Space) :
    ‖radialTurn β k x‖ = ‖x‖ := (turnLinear (β ‖x‖) k).norm_map _

def single {ν : ℝ → ℝ} (h : Measurable ν) (δ : ℝ) : Law (volume : Measure Space) where
  run := radialTurn (angle ν δ)
  preserves := radialTurn_preserving (measurable_angle h δ)

abbrev species (ι : Type) [MeasurableSpace ι] : Measure (ι × Space) := Measure.count.prod volume

variable {ι : Type} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    {ν : ι → ℝ → ℝ} (h : ∀ i, Measurable (ν i)) (δ : ℝ)

def multi : Law (species ι) where
  run k z := (z.1,radialTurn (angle (ν z.1) δ) k z.2)
  preserves k := by
    let F i := radialTurn (angle (ν i) δ) k
    have e (i) : MeasurePreserving (F i) volume volume :=
      radialTurn_preserving (measurable_angle (h i) δ) k
    have m : Measurable (Function.uncurry F) :=
      measurable_from_prod_countable_right fun i => (e i).measurable
    exact (MeasurePreserving.id Measure.count).skew_product m
      (ae_of_all _ fun i => (e i).map_eq)

theorem multi_norm (k : Turn) (z : Space × ι × Space) :
    ‖((multi h δ).phase k z).2.2‖ = ‖z.2.2‖ := radial_norm _ _ _

theorem multi_test (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Density (species ι) p) :
    ∀ᵐ z ∂(volume : Measure Space).prod (species ι), (multi h δ).generator p δ u z =
      AngleTest.operator (fun v => u (z.1,z.2.1,v)) z.2.2 (ν z.2.1 ‖z.2.2‖) δ :=
  (multi h δ).generator_ae p δ u

theorem multi_support (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Density (species ι) p) (R : ι → ℝ)
    (e : ∀ᵐ z ∂(volume : Measure Space).prod (species ι), R z.2.1 < ‖z.2.2‖ → u z = 0) :
    ∀ᵐ z ∂(volume : Measure Space).prod (species ι), R z.2.1 < ‖z.2.2‖ →
      (multi h δ).mix p u z = 0 := by
  filter_upwards [(multi h δ).mix_ae p u,
    ae_all_iff.mpr fun k => ((multi h δ).mp k).quasiMeasurePreserving.ae e] with z a b j
  rw [a,Finset.sum_eq_zero (fun k _ => b k (by rw [multi_norm];exact j)),zero_div]

theorem multi_moment (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Density (species ι) p)
    (w : Space → ι → ℝ → ℝ)
    (e : Integrable (fun z : Space × ι × Space => w z.1 z.2.1 ‖z.2.2‖ * u z)
      (volume.prod (species ι))) :
    ∫ z, w z.1 z.2.1 ‖z.2.2‖ * (multi h δ).mix p u z ∂volume.prod (species ι) =
      ∫ z, w z.1 z.2.1 ‖z.2.2‖ * u z ∂volume.prod (species ι) :=
  (multi h δ).moment p u (fun z => w z.1 z.2.1 ‖z.2.2‖)
    (fun k z => by rw [multi_norm];rfl) e

end PlasmaLean.Circular.Construction.Flow.Persist.RelJump
