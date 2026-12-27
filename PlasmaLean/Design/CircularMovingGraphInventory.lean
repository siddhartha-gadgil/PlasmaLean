/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBackward
public import PlasmaLean.Design.CircularMovingGraphMomentFloors
public import PlasmaLean.Design.CircularMovingGraphReverseExtension

/-! # Interior inventory at every observation time -/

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

variable {B : Space → Space} {U K W S : Set Space} {h β δ : ℝ}

theorem interior_inventory (vac : VacuumField W B) (cp : IsCompact K) (sub : K ⊆ W)
    (op : IsOpen U) (uk : U ⊆ K) (cs : IsCompact S) (su : S ⊆ U)
    (k : ℝ) (ph : 0 < h) (pb : 0 < β) (pd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop, 0 < L ∧
      ∀ F φ, EqOn F (fun x => B (L⁻¹ • x)) ((fun x => L • x) '' K) →
      ReversibleFlow k (cartField F) φ →
      ∀ n : ℕ, ∀ t ∈ Icc 0 h, n*h+t ≤ c*L^2 →
        MomentFloors β δ ((fun x => L • x) '' S)
          (fun x v => deficit φ ((fun x => L • x) '' U) h n t (Liouville.phase x v)) := by
  obtain ⟨V,pv,mom⟩ := flight_moments pb pd
  obtain ⟨c,pc,go⟩ := compact_prefix vac cp sub op uk cs su (-k) ph pv (half_pos pd)
  refine ⟨c,pc,?_⟩
  filter_upwards [go] with L data
  refine ⟨data.1,?_⟩
  intro F φ eq f n t ht hn
  apply mom
  · have o : IsOpen ((fun x => L • x) '' U) :=
      (Homeomorph.smulOfNeZero L data.1.ne').isOpenMap _ op
    have cm : Continuous (Function.uncurry Liouville.phase) := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp [Function.uncurry,Liouville.phase] <;> fun_prop
    exact (deficit_measurable f.joint o h n t).comp cm.measurable
  · exact fun x v => deficit_probability f _ _ _ _ _
  · intro x hx v hv
    obtain ⟨p,r,e⟩ := deficit_risk f ((fun x => L • x) '' U) h n t x v
    rw [e]
    exact data.2 _ (f.physical eq) n t ht hn x hx (-v) (by rwa [norm_neg]) p r

end Flights
end Persist
end PlasmaLean.Circular.Construction.Flow
