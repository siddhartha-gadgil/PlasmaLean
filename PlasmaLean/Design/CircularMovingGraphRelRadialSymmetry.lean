/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSurvive

/-! # Orthogonal invariance of the physical channel and covariance of its boost -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable (e : Space ≃ₗᵢ[ℝ] Space)

/-- Simultaneous orthogonal transformation of both fuel momenta. -/
def rotatePair (p : Space × Space) := (e p.1,e p.2)

/-- Scaling standard momentum into physical units commutes with the orthogonal action. -/
theorem scaled_rotate (m θ : ℝ) (x : Space) : scaled m θ (e x) = e (scaled m θ x) := by
  simp only [scaled,map_smul]

/-- Both outgoing kinematic tests use the same transformed pair. -/
theorem momenta_rotate (θ : ℝ) (p : Space × Space) :
    momenta θ (rotatePair e p) = rotatePair e (momenta θ p) := by
  simp only [momenta,rotatePair,scaled_rotate,map_smul]

/-- Orthogonal invariance of the total energy of a single lab particle. -/
theorem labH_rotate (m : ℝ) (x : Space) : Collision.H m (e x) = Collision.H m x := by
  rw [Collision.H,Collision.H,e.norm_map]

/-- Covariance of total lab momentum. -/
theorem labP_rotate (p : Space × Space) :
    (Collision.labFrame (rotatePair e p)).P = e (Collision.labFrame p).P := by
  change e p.1 + e p.2 = e (p.1+p.2)
  rw [map_add]

/-- Invariance of total lab energy. -/
theorem labU_rotate (p : Space × Space) :
    (Collision.labFrame (rotatePair e p)).U = (Collision.labFrame p).U :=
  congrArg₂ (·+·) (labH_rotate e Collision.D p.1) (labH_rotate e Collision.T p.2)

/-- Invariance of the energy in the frame of zero total momentum. -/
theorem labW_rotate (p : Space × Space) :
    (Collision.labFrame (rotatePair e p)).W = (Collision.labFrame p).W := by
  change √((Collision.labFrame (rotatePair e p)).U^2 -
    ‖(Collision.labFrame (rotatePair e p)).P‖^2) = _
  rw [labU_rotate,labP_rotate,e.norm_map]
  rfl

/-- The rotationless boost commutes with every common spatial orthogonal map.
This includes both particle species and either outgoing direction. -/
theorem boost_rotate (p : Space × Space) (h : ℝ) (w : Space) :
    (Collision.labFrame (rotatePair e p)).momentum h (e w) =
      e ((Collision.labFrame p).momentum h w) := by
  unfold Collision.Frame.momentum Collision.Frame.coeff Collision.Frame.shift
  rw [labP_rotate,labU_rotate,labW_rotate,e.inner_map_map,map_add,map_smul]

/-- Invariance of the flux multiplier. -/
theorem flux_rotate (p : Space × Space) : flux (rotatePair e p) = flux p := by
  simp only [flux,rotatePair,labH_rotate,e.inner_map_map]

/-- Invariance of the accepted laboratory kernel, including both cutoffs. -/
theorem kernel_rotate (c θ : ℝ) (p : Space × Space) :
    kernel c θ (rotatePair e p) = kernel c θ p := by
  rw [kernel,kernel,momenta_rotate]
  unfold nuclear energy
  rw [labW_rotate,flux_rotate]
  simp only [energyAt,rotatePair,e.norm_map]

/-- Invariance of the conditional mean alpha energy used in the pressure ledger. -/
theorem mean_rotate (θ : ℝ) (p : Space × Space) :
    H θ (rotatePair e p) = H θ p := by
  simp only [H,labMean,momenta_rotate,labW_rotate,labU_rotate]

/-- A preserved reference measure remains preserved after multiplication
by a measurable invariant density. -/
theorem invariant_density {ρ : Measure Space} (mp : MeasurePreserving e ρ ρ)
    {w : Space → ENNReal} (m : Measurable w) (h : ∀ x, w (e x) = w x) :
    MeasurePreserving e (ρ.withDensity w) (ρ.withDensity w) := by
  refine ⟨mp.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply mp.measurable hs,withDensity_apply _ (mp.measurable hs),
    withDensity_apply _ hs,← (mp.restrict_preimage hs).map_eq,lintegral_map m mp.measurable]
  simp only [h]

/-- Orthogonal invariance of the cut, normalized probability law itself. -/
theorem law_rotate {θ : ℝ} (ht : θ ∈ Icc (15:ℝ) 15.01) :
    MeasurePreserving e (law ht) (law ht) := by
  have a : MeasurePreserving e standard standard := by
    refine invariant_density e e.measurePreserving ?_ ?_
    · unfold gasMax
      fun_prop
    · intro x
      simp only [gasMax,e.norm_map]
  let d := window_filter.cut ht
  have m : Measurable (fun x => ENNReal.ofReal (d.c x/d.mass)) :=
    (d.mc.div_const _).ennreal_ofReal
  refine invariant_density e a m fun x => ?_
  change ENNReal.ofReal (window (energyAt θ (e x))/d.mass) =
    ENNReal.ofReal (window (energyAt θ x)/d.mass)
  rw [energyAt,energyAt,e.norm_map]

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
