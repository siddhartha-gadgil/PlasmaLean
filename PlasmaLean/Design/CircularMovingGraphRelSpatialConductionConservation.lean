/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionCarriers

/-! # The exact absolute charge moment for all times of the kinetic solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Sample

variable {R M L D t e : ℝ}

private theorem spatial_constant {x : Space} (hx : x ∈ closedBall (0:Space) R) :
    (Spatial.bump R : Space → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
  have h : dist x 0 < (Spatial.bump R).rIn :=
    (mem_closedBall.mp hx).trans_lt ((le_abs_self R).trans_lt (lt_add_one _))
  filter_upwards [closedBall_mem_nhds_of_mem h] with y hy
  exact (Spatial.bump R).one_of_mem_closedBall hy

theorem absolute_stream (wt : Fin 6 → ℝ) (ht : t ∈ Icc (0:ℝ) 10) (x : Space)
    (X : Transport.Values) (v : Cell)
    (off : ∀ᵐ y ∂Species.μ, y.2 ∉ ball (0:Space) D → v y = 0)
    (outside : x ∉ closedBall 0 R → v = 0) :
    integralTest (Transport.streaming masses (charges e)
      (absoluteProbe wt D (Spatial.bump R)) t x X) v = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [off] with y h
  by_cases hx : x ∈ closedBall 0 R
  · by_cases d : y.2 ∈ ball (0:Space) D
    · have l := Spatial.select_stream (i:=y.1) (m:=masses) (q:=charges e) (X:=X)
        (Spatial.bump R).contDiff
        (show ContDiff ℝ ∞ (fun _ : Space => wt y.1) from contDiff_const) ht x d
      change v y * Transport.streaming masses (charges e)
        (Spatial.select D y.1 (Spatial.bump R) (fun _ => wt y.1)) t x X (y.1,y.2) = 0
      rw [l,(spatial_constant hx).fderiv_eq]
      simp
    simp [h d]
  simp [outside hx]

variable {b : Calibrated} {P : Parameters} {rate : Fin 6 → ℝ → ℝ}
    {g : Fin 6 → Average.Spacetime → Space → ℝ} {x₀ : Total}
    {U : MaxwellGroup.State} {H : Space → Space} {J : ℝ → MaxwellGroup.State}
    {u : ℝ → Space → Cell}

/-- Test the exact kinetic law with any conserved species combination. -/
theorem count_conserved {wt : Fin 6 → ℝ} (law : CountLaw wt)
    (w : WholePulse b P masses (charges e) rate 10 L R M g x₀ U H J)
    (p : Every.Traces b P masses (charges e) rate 10 L R M g x₀ U H J u)
    (hr : ∀ i, Measurable (rate i)) (sg : Singular L rate)
    (ht : t ∈ Icc (0:ℝ) 10) :
    (∫ x, countMoment wt (u t x)) = ∫ x, countMoment wt (u 0 x) := by
  obtain ⟨_,q⟩ := (p.box 0 0).exists
  have pm := q.1.trans q.2
  obtain ⟨Z,l,off⟩ := Planar.Kinetic.raw_support P M L pm b
  let D := Z + 1
  let a : Space → ℝ := Spatial.bump R
  let φ := absoluteProbe wt D a
  have d : Z < D := lt_add_one _
  have sub := closedBall_subset_ball (x:=(0:Space)) (l.trans_lt d)
  have supp (s x) : ∀ᵐ y ∂Species.μ, y.2 ∉ ball (0:Space) D → u s x y = 0 :=
    (p.support s x).mono fun _ o r => o (mt (@sub _) r)
  obtain ⟨k,c⟩ := absolute_test wt D (Spatial.bump R).contDiff (Spatial.bump R).hasCompactSupport
  have tr (t : ℝ) (ht : t ∈ Icc 0 10) :
      (∫ x, countMoment wt (u t x)) = kineticRHS b P masses (charges e) rate t L g x₀ U H J φ := by
    rw [← p.trace t ht φ k c]
    apply integral_congr_ae
    filter_upwards with x
    have eq : integralTest (cellTest φ (WithLp.toLp 2 (t,x))) (u t x) = a x * countMoment wt (u t x) :=
      absolute_pair wt a ht x (u t x) (supp t x)
    rw [eq]
    by_cases hx : x ∈ closedBall (0:Space) R
    · rw [show a x = 1 from (spatial_constant hx).eq_of_nhds,one_mul]
    rw [p.spatial t x hx,moment_zero,mul_zero]
  have react : (∫ s in (0:ℝ)..t, unrestricted b P L g φ s) = 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) p.slices,
      ae_restrict_mem measurableSet_Ioc] with s hs st
    apply integral_eq_zero_of_ae
    filter_upwards [hs] with x eq
    have h : Planar.Kinetic.Packed P M L (u s x) :=
      ⟨pm,p.box s x,p.fuel s x,p.support s x⟩
    rw [← eq]
    exact (absolute_pair wt a ⟨st.1.le,st.2.trans ht.2⟩ x (rawLaw b P (u s x))
      (D:=D) ((off _ h).mono fun _ l q => l (fun r => q (closedBall_subset_ball d r)))).trans
        ((congrArg (a x * ·) (law.source b h)).trans (mul_zero _))
  have ang : angularLimit t L g φ rate = 0 := by
    rw [(Every.angle w pm k c hr sg ht.2).2,integral_prod _ (Every.angle w pm k c hr sg ht.2).1]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) p.slices,
      ae_restrict_mem measurableSet_Ioc] with s hs st
    apply integral_eq_zero_of_ae
    filter_upwards [hs] with x eq
    change cellLap φ rate _ (Transport.stateAt L g s x) = 0
    rw [← eq,cellLap]
    apply Finset.sum_eq_zero
    intro i _
    apply integral_eq_zero_of_ae
    filter_upwards [species_ae (supp s x) i] with y ly
    by_cases yy : y ∈ ball (0:Space) D
    · have l := Spatial.select_lap (i:=i) (a:=a) (h:=fun _ => wt i)
        (show s ∈ Icc 0 10 from ⟨st.1.le,st.2.trans ht.2⟩) x yy
      change u s x (i,y) * (rate i ‖y‖ * Bath.AngleTest.lap
        (fun v => Spatial.select D i a (fun _ => wt i) i (s,x,v)) y) = 0
      rw [l]
      simp [Bath.AngleTest.lap,Bath.AngleTest.curve,Function.comp_def]
    rw [ly yy,zero_mul];rfl
  rw [tr t ht,tr 0 (by simp),kineticRHS,react,ang,kineticRHS,intervalIntegral.integral_same,
    show angularLimit 0 L g φ rate = 0 from by simp [angularLimit,Sample.region,Pulse.slab],
    FieldData.streamField,FieldData.streamField,intervalIntegral.integral_same,
    zero_add,add_zero,add_zero,add_eq_left]
  rw [intervalIntegral.integral_of_le ht.1]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) p.slices,
    ae_restrict_mem measurableSet_Ioc] with s hs st
  apply integral_eq_zero_of_ae
  filter_upwards [hs] with x eq
  rw [← eq]
  exact absolute_stream wt ⟨st.1.le,st.2.trans ht.2⟩ x _ _ (supp s x) (p.spatial s x)

/-- The actual kinetic solution conserves total absolute charge on the
closed pulse interval. No magnetic amplitude or momentum cutoff appears
in the value of the moment. -/
theorem carriers_conserved (w : WholePulse b P masses (charges e) rate 10 L R M g x₀ U H J)
    (p : Every.Traces b P masses (charges e) rate 10 L R M g x₀ U H J u)
    (hr : ∀ i, Measurable (rate i)) (sg : Singular L rate)
    (ht : t ∈ Icc (0:ℝ) 10) :
    (∫ x, carriers (u t x)) = ∫ x, carriers (u 0 x) :=
  count_conserved carrier_law w p hr sg ht

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
