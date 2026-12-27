/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallMatch
public import PlasmaLean.Design.CircularMovingGraphWallDrift
public import PlasmaLean.Design.CircularMovingGraphWallAdvect

/-! # Physical core slides and the relative conservation law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
variable {B V : Space → Space} {x : Space}

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)

variable {X Y : Space → Space} {Φ : ℝ → Space ≃ₜ Space}

def advected (B : Space → Space) (Φ : ℝ → Space ≃ₜ Space) (r : ℝ) :=
  pushField (Φ r) B

def concentration (Φ : ℝ → Space ≃ₜ Space) (r : ℝ) (x : Space) :=
  (fderiv ℝ (Φ r) ((Φ r).symm x)).det⁻¹

/-- The relative core motion changes only labels at the inner boundary.
The full displacement is measured after applying the common map. -/
structure CorePath (D : Set Space) (V X : Space → Space) (Φ : ℝ → Space ≃ₜ Space) : Prop where
  start : Φ 0 = Homeomorph.refl _
  smooth : ContDiff ℝ 2 (fun z : ℝ × Space => Φ z.1 z.2)
  rate : ∀ x ∈ closure D, HasDerivAt (fun t => Φ t x) ((X - V) x) 0
  reverse : ∀ t, (Φ t).symm = Φ (-t)
  preserve : ∀ t, Φ t '' D = D ∧ ∀ x ∈ closure D, 0 < (fderiv ℝ (Φ t) x).det
  full : ∀ x ∈ closure D, HasDerivAt (fun t => Φ t x + t • V (Φ t x)) (X x) 0

theorem CorePath.initial {D : Set Space} (h : CorePath D V X Φ) (B : Space → Space) :
    EqOn (advected B Φ 0) B D ∧ EqOn (concentration Φ 0) (fun _ => 1) D := by
  have e : ∀ x, fderiv ℝ (Φ 0) x = ContinuousLinearMap.id ℝ Space := by
    intro x
    rw [h.start]
    exact fderiv_id
  have t : (ContinuousLinearMap.id ℝ Space).det = 1 := LinearMap.det_id
  constructor <;> intro x _
  · simp only [advected,pushField,e,t,abs_one,inv_one,one_smul,ContinuousLinearMap.id_apply]
    rw [h.start]
    rfl
  simp only [concentration,e,t,inv_one]

include u

theorem sliding (cv : ContDiff ℝ 2 V) (cx : ContDiff ℝ 2 X) (t : Slide i Ψ (X-V)) :
    ∃ Φ, CorePath (core v.R v.z) V X Φ := by
  obtain ⟨Φ,e,c,d,l,h⟩ := drift_group u (cx.sub cv) t
  refine ⟨Φ,e,c,d,l,h,?_⟩
  intro x hx
  have rate := d x hx
  have dv := ((cv.differentiable (by norm_num) (Φ 0 x)).hasFDerivAt.comp_hasDerivAt 0 rate)
  have p := rate.add ((hasDerivAt_id' (0:ℝ)).smul dv)
  simpa [e] using! p

theorem relative_of_rates (h : CorePath (core v.R v.z) V X Φ)
    (regular : ∃ s : ℝ, 0 < s ∧
      ContinuousOn (Function.uncurry (slipRate (advected v.F Φ)))
        (closedBall 0 s ×ˢ closure (core v.R v.z)) ∧
      ContinuousOn (Function.uncurry (slipRate (concentration Φ)))
        (closedBall 0 s ×ˢ closure (core v.R v.z)))
    (field : EqOn (slipRate (advected v.F Φ) 0) (frozen (X-V) v.F) (core v.R v.z))
    (density : EqOn (slipRate (concentration Φ) 0)
      (fun x => -fieldDiv (X-V) x) (core v.R v.z)) :
    Relative (core v.R v.z) v.F (X-V) (advected v.F Φ) (concentration Φ) := by
  obtain ⟨a,b⟩ := h.initial v.F
  have m := (advect u h.start h.smooth (Eventually.of_forall h.preserve)).filter_mono
    (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  refine ⟨a,b,regular,?_,m.mono (fun _ e => e.2),field,density⟩
  filter_upwards [m] with r hr
  simp only [real_inner_self_eq_norm_sq]
  exact hr.1

end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
