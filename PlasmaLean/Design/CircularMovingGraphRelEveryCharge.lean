/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEveryTrace
public import PlasmaLean.Design.CircularMovingGraphRelSpatialObserved
public import PlasmaLean.Design.CircularMovingGraphRelRetardedCompleteRun

/-! # Charge continuity at all times -/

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

def chargeProbe (D e : ℝ) (a : Space → ℝ) : Weight :=
  fun i => Spatial.select D i a (fun _ => charges e i) i

def net (e : ℝ) (v : Cell) : ℝ := ∫ y, v y * charges e y.1 ∂Species.μ

theorem charge_test (D e : ℝ) (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) :
    Test (chargeProbe D e a) ∧ ∀ i, ContDiff ℝ 2 (chargeProbe D e a i) := by
  have h (i : Fin 6) := Spatial.select_test (i:=i) D ca ka
    (show ContDiff ℝ ∞ (fun _ : Space => charges e i) from contDiff_const)
  exact ⟨⟨fun i => (h i).1.cont i,fun i => (h i).1.supp i⟩,fun i => (h i).2 i⟩

theorem charge_pair (a : Space → ℝ) (e : ℝ) (ht : t ∈ Icc (0:ℝ) 10) (x : Space)
    (v : Species.Momentum → ℝ) (off : ∀ᵐ y ∂Species.μ, y.2 ∉ ball (0:Space) D → v y = 0) :
    (∫ y, v y * cellTest (chargeProbe D e a) (WithLp.toLp 2 (t,x)) y ∂Species.μ) =
      a x * ∫ y, v y * charges e y.1 ∂Species.μ := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [off] with y h
  by_cases d : y.2 ∈ ball (0:Space) D
  · have l := (Spatial.select_local (i:=y.1) (a:=a)
      (h:=fun _ => charges e y.1) ht x d).eq_of_nhds
    change v y * Spatial.select D y.1 a (fun _ => charges e y.1) y.1 (t,x,y.2) = _
    rw [l]; ring
  rw [h d,zero_mul,zero_mul,mul_zero]

theorem charge_stream (ca : ContDiff ℝ ∞ a) (e : ℝ) (ht : t ∈ Icc (0:ℝ) 10) (x : Space)
    (X : Transport.Values) (v : Cell)
    (off : ∀ᵐ y ∂Species.μ, y.2 ∉ ball (0:Space) D → v y = 0) :
    integralTest (Transport.streaming masses (charges e) (chargeProbe D e a) t x X) v =
      fderiv ℝ a x (readE (∫ y, v y • Species.weight masses (charges e) y ∂Species.μ)) := by
  have i : Integrable (fun y => v y • Species.weight masses (charges e) y) Species.μ := by
    refine (L1.integrable_coeFn v).smul_bdd ‖charges e‖
      (Species.weight_cont masses (charges e) masses_pos).measurable.aestronglyMeasurable ?_
    exact ae_of_all _ (Species.weight_norm masses (charges e) masses_pos)
  rw [← readE.integral_comp_comm i,← (fderiv ℝ a x).integral_comp_comm (readE.integrable_comp i)]
  apply integral_congr_ae
  filter_upwards [off] with y h
  have re (z : Space) : readE (Species.electric z) = z := by
    ext j
    fin_cases j <;> simp [readE,Species.electric]
  by_cases d : y.2 ∈ ball (0:Space) D
  · have l := Spatial.select_stream (i:=y.1) (m:=masses) (q:=charges e) (X:=X) ca
      (show ContDiff ℝ ∞ (fun _ : Space => charges e y.1) from contDiff_const) ht x d
    change v y * Transport.streaming masses (charges e)
      (Spatial.select D y.1 a (fun _ => charges e y.1)) t x X (y.1,y.2) = _
    rw [l]
    simp [Species.weight,re]
  simp [h d]

end Every
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
