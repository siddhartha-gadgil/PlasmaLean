/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistExact

/-! # Complex transport for an analytic lift on an open section band -/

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

open RotationSeries

variable {S : Set Plane} {T : Plane → Plane} {ρ : Plane → ℝ}
  {P : Angles → Angles} {q : Angles → ℂ} {Y : ℝ → Plane} {X : ℂ → Angles} {Ω : ℝ}

theorem hol_return (deg : ∀ y, T (y+((2*π,0):Plane)) = T y + ((2*π,0):Plane)) :
    ∃ P : Angles → Angles, (∀ z, P (z+((2*π,0):Angles)) = P z + ((2*π,0):Angles)) ∧
    (∀ y, P (embedPoint y) = embedPoint (T y)) ∧
    ∀ y, AnalyticAt ℝ T y → AnalyticAt ℂ P (embedPoint y) := by
  have per : Function.Periodic (fun y => T y - y) ((2*π,0) : Plane) := by
    intro y
    simp [deg]
  obtain ⟨a,pa,ea,aa⟩ := scalar_extension (fun y => (T y - y).1) (fun y => congrArg Prod.fst (per y))
  obtain ⟨b,pb,eb,ab⟩ := scalar_extension (fun y => (T y - y).2) (fun y => congrArg Prod.snd (per y))
  refine ⟨fun z => z + (a z,b z),?_,?_,?_⟩
  · intro z
    simp only [pa z,pb z]
    abel
  · intro y
    simp only [ea,eb]
    ext <;> simp [embedPoint]
  · intro y hy
    have d := hy.sub analyticAt_id
    exact analyticAt_id.add ((aa y (analyticAt_fst.comp d)).prod (ab y (analyticAt_snd.comp d)))

theorem hol_law (op : IsOpen S) (atT : AnalyticOnNhd ℝ T S) (area : Preserves S T ρ)
    (agree : ∀ x : Plane, P (embedPoint x) = embedPoint (T x))
    (den : ∀ x : Plane, q (embedPoint x) = ((ρ x)⁻¹ : ℝ))
    (ap : ∀ x ∈ S, AnalyticAt ℂ P (embedPoint x))
    (aq : ∀ x ∈ S ∪ T '' S, AnalyticAt ℂ q (embedPoint x))
    (x : Plane) (hx : x ∈ S) :
    ∀ᶠ z in 𝓝 (embedPoint x), (fderiv ℂ P z).det * q z = q (P z) := by
  have a := ap x hx
  have b : AnalyticAt ℂ q (P (embedPoint x)) := by
    rw [agree]
    exact aq _ (Or.inr (mem_image_of_mem _ hx))
  have an : AnalyticAt ℂ (fun z => (fderiv ℂ P z).det * q z - q (P z)) (embedPoint x) :=
    ((det_analytic a).mul (aq x (Or.inl hx))).sub (b.comp a)
  refine (real_identity an ?_).mono fun _ h => sub_eq_zero.mp h
  filter_upwards [op.eventually_mem hx] with u hu
  rw [real_det (Eventually.of_forall agree) (ap u hu).differentiableAt (atT u hu).differentiableAt,
    agree,den,den,← Complex.ofReal_mul,sub_eq_zero]
  apply congrArg Complex.ofReal
  have pu := (area.2.2.2.2.1 u (Or.inl hu)).2
  have pv := (area.2.2.2.2.1 _ (Or.inr (mem_image_of_mem T hu))).2
  field_simp
  nlinarith [(area.2.2.2.2.2 u hu).1]

end Persist

end PlasmaLean.Circular.Construction.Flow
