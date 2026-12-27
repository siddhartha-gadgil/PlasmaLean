/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFlux
public import PlasmaLean.Design.CircularMovingGraphRelStocks
public import PlasmaLean.Design.CircularMovingGraphRelKernelReserve
public import PlasmaLean.Design.CircularMovingGraphAngularSphere

/-! # The actual uniform angular law and the ten-second pressure stocks -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel


/-- The normalized Euclidean solid angle in the centre of momentum. -/
def isotropic : Measure Direction := (solidAngle univ)⁻¹ • solidAngle

instance : IsProbabilityMeasure isotropic := by
  refine ⟨ENNReal.inv_mul_cancel ?_ (measure_ne_top solidAngle univ)⟩
  unfold solidAngle
  rw [Measure.toSphere_apply_univ]
  exact mul_ne_zero (by simp [Space]) (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num))).ne'

theorem isotropic_preserving (e : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving (onDirections e) isotropic isotropic :=
  (preserves_solidAngle e).smul_measure _

theorem isotropic_unit : ∀ᵐ y : Direction ∂isotropic, ‖(y : Space)‖ = 1 :=
  ae_of_all _ fun _ => by simp

theorem isotropic_center : (∫ y, (y : Space) ∂isotropic) = 0 := by
  let e : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
  have h := (isotropic_preserving e).integral_comp (onDirections e).measurableEmbedding
    (fun y => (y : Space))
  change (∫ y, -(y : Space) ∂isotropic) = _ at h
  rw [integral_neg] at h
  have a : (2:ℝ) • (∫ y, (y : Space) ∂isotropic) = 0 := by
    rw [two_smul,← neg_add_cancel (∫ y, (y : Space) ∂isotropic)]
    exact congrArg (· + _) h.symm
  exact (smul_eq_zero.mp a).resolve_left (by norm_num)

variable {θ c : ℝ}

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {q t : ℝ} {u v : ℝ → Space → ℝ}
   (hc : c ∈ Icc 52000 52002) (ht : θ ∈ Icc (15:ℝ) 15.01)
   (d : Depletion (law ht) (law ht) q 10 (kernel c θ) u v)


/-- The actual loss and input powers on the same depletion solution. -/
def rates : Rates where
  rate := eventRate (law ht) (law ht) q (kernel c θ) u v
  power := spent (law ht) (law ht) q (kernel c θ) u v (H θ)
  pressure := spent (law ht) (law ht) q (kernel c θ) u v (hαU θ isotropic Subtype.val)
  loss := spent (law ht) (law ht) q (kernel c θ) u v (incidentU θ)
  cR := d.continuous_eventRate
  cY := (angular_fluxes hc ht d measurable_subtypeVal isotropic_unit isotropic_center).1
  cU := (angular_fluxes hc ht d measurable_subtypeVal isotropic_unit isotropic_center).2.1
  cL := (angular_fluxes hc ht d measurable_subtypeVal isotropic_unit isotropic_center).2.2.1
  intensity := fun _ => intensity hc ht d
  cumulative := fun _ => burn_lt hc ht d
  bounds := (angular_fluxes hc ht d measurable_subtypeVal isotropic_unit isotropic_center).2.2.2

/-- The same inventories realize the absorbed gain and the deposition
inequality at every intermediate time. -/
theorem deposits (s : Stocks (rates hc ht d)) :
    16.398 < 17589*s.burn 10/50 ∧ ∀ t ∈ Icc (0:ℝ) 10,
    0.0111*t ≤ 3500*s.burn t - ∫ u in (0:ℝ)..t, 3*s.energy u := by
  constructor
  · rw [s.events (by constructor <;> norm_num)]
    exact gain hc ht d
  · intro t h
    rw [s.events h]
    exact K4 hc ht d s.ze s.de h

/-- A common calibrated radial fuel launch for all admitted densities.
The ash and initial fuel pressure moments enter only in the readout. -/
theorem isotropic_stocks :
    ∃ θ, ∃ h : θ ∈ Icc (15:ℝ) 15.01, Launch (law h) (capped θ) ∧
    ∀ c, ∀ a : c ∈ Icc (52000:ℝ) 52002, ∀ q ∈ Icc (0.009:ℝ) 0.01,
    ∃ u v, ∃ d : Depletion (law h) (law h) q 10 (kernel c θ) u v,
    ∃ s : Stocks (rates a h d), 16.398 < 17589*s.burn 10/50 ∧
    ∀ t, ∀ l : t ∈ Icc (0:ℝ) 10,
      0.0111*t ≤ 3500*s.burn t - (∫ u in (0:ℝ)..t, 3*s.energy u) ∧
      ∀ U A, ∀ p : U ∈ Ioc (22.49:ℝ) 22.5, ∀ b : A ∈ Icc (0:ℝ) 22.5,
        let z := s.state p b l
        z.ions + mix z.electron 13 31 + z.fast = 48 ∧
        16.74 < z.electron ∧ z.electron ≤ 30.035-z.fast := by
  obtain ⟨θ,h,i,_⟩ := calibrated
  refine ⟨θ,h,i,fun _ a _ b => ?_⟩
  obtain ⟨u,v,e⟩ := depletion_exists a h b
  obtain ⟨s⟩ := stocks_exist (rates a h e)
  obtain ⟨g,k⟩ := deposits a h e s
  exact ⟨u,v,e,s,g,fun _ l => ⟨k _ l,fun _ _ p m =>
    ⟨(s.state p m l).inventory,(s.state p m l).range⟩⟩⟩

end Kernel
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
