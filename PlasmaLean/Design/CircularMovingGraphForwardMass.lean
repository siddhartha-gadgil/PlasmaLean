/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorWindow
public import PlasmaLean.Design.CircularMovingGraphMomentIntegral

/-! # Forward inventories of a spatial control volume -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation


namespace Persist
open Metric



namespace Flights
open scoped RealInnerProductSpace Classical





open Liouville


variable {G : Vec3 → Vec3} {k : ℝ} {φ : ℝ → Phase → Phase} {U : Set Space}


open scoped ENNReal

def forwardMass (φ : ℝ → Phase → Phase) (U : Set Space) (h : ℝ) (n : ℕ)
    (t β : ℝ) (en : Bool) (D : Set Space) : ℝ≥0∞ :=
  ∫⁻ z, (killedLeg φ U h ∘ fairFlip)^[n]
    (killedLeg φ U t ((loc ⁻¹' D).indicator 1)) z ∂ensemble (Liouville.weight β en)

theorem loc_cont : Continuous loc := by
  unfold loc Liouville.position
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> exact continuous_apply _

theorem forward_formula (f : ReversibleFlow k G φ) (cg : ContDiff ℝ 1 G)
    (op : IsOpen U) (h : ℝ) (n : ℕ) (t β : ℝ) (en : Bool)
    {D : Set Space} (md : MeasurableSet D) :
    forwardMass φ U h n t β en D =
    ∫⁻ z, (loc ⁻¹' D).indicator (1 : Phase → ℝ≥0∞) z *
      ENNReal.ofReal (1 - deficit φ U h n t z) ∂ensemble (Liouville.weight β en) :=
  (inventory_dual f cg (measurable_weight β en) op h t n
    (measurable_one.indicator (loc_cont.measurable md))).symm

theorem forward_upper (f : ReversibleFlow k G φ) (cg : ContDiff ℝ 1 G)
    (op : IsOpen U) (h : ℝ) (n : ℕ) (t β : ℝ) (en : Bool)
    {D : Set Space} (md : MeasurableSet D) :
    forwardMass φ U h n t β en D ≤ ensemble (Liouville.weight β en) (loc ⁻¹' D) := by
  rw [forward_formula f cg op h n t β en md]
  refine (lintegral_mono (g := (loc ⁻¹' D).indicator 1) ?_).trans ?_
  · intro z
    apply mul_le_of_le_one_right bot_le
    simpa using ENNReal.ofReal_le_ofReal (sub_le_self (1:ℝ)
      (deficit_probability f U h n t z).1)
  · simp [lintegral_indicator (loc_cont.measurable md)]

theorem forward_lower (f : ReversibleFlow k G φ) (cg : ContDiff ℝ 1 G)
    (op : IsOpen U) {h : ℝ} {n : ℕ} {t β δ : ℝ} {S : Set Space}
    (fl : MomentFloors β δ S (fun x v => deficit φ U h n t (Liouville.phase x v)))
    (en : Bool) {D : Set Space} (sub : D ⊆ S) (md : MeasurableSet D) (fd : volume D ≠ ⊤) :
    ENNReal.ofReal (1-δ) * ensemble (Liouville.weight β en) (loc ⁻¹' D) ≤
      forwardMass φ U h n t β en D := by
  rw [forward_formula f cg op h n t β en md]
  exact moment_integral fl (deficit_measurable f.joint op h n t)
    (deficit_probability f U h n t) en sub md fd

theorem forward_at_zero (f : ReversibleFlow k G φ) (cg : ContDiff ℝ 1 G)
    (op : IsOpen U) (h β : ℝ) (en : Bool) {D : Set Space}
    (md : MeasurableSet D) (du : D ⊆ U) :
    forwardMass φ U h 0 0 β en D = ensemble (Liouville.weight β en) (loc ⁻¹' D) := by
  rw [forward_formula f cg op h 0 0 β en md]
  have eq : ∀ z, (loc ⁻¹' D).indicator (1 : Phase → ℝ≥0∞) z *
      ENNReal.ofReal (1 - deficit φ U h 0 0 z) = (loc ⁻¹' D).indicator 1 z := by
    intro z
    by_cases hz : z ∈ loc ⁻¹' D
    · have safe : z ∈ clearLeg φ U 0 := by
        intro s hs
        rw [le_antisymm hs.2 hs.1,neg_zero,f.start]
        exact du hz
      simp [deficit,missed,safe,turns]
    · simp [hz]
  simp_rw [eq]
  simp [lintegral_indicator (loc_cont.measurable md)]

end Flights
end Persist
end PlasmaLean.Circular.Construction.Flow
