/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTuned

/-! # Straightening the marked metric throughout the complex strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric JetData
open scoped Interval

open PlasmaLean.Circular.Construction.Flow Persist
open scoped RealInnerProductSpace

namespace MetricSheet
variable {t m M β ω : ℝ} (S : MetricSheet t m M β) {K B : Map3}

theorem marked_real (seed : MarkedSeed K B ω β) (eq : S.g = induced K B)
    (pot : S.F = seed.F) (z : ℝ × ℝ) :
    S.f.H 0 (embedPoint z) (z.1,S.P (embedPoint z)) = -S.Q (embedPoint z) ∧
    S.f.V 0 (embedPoint z) (z.1,S.P (embedPoint z)) = ω := by
  let g := induced K B
  let p := fderiv ℝ seed.F z (1,0)
  let q := fderiv ℝ seed.F z (0,1)
  have ext : S.f.Extends g := by unfold g; rw [← eq]; exact S.ext
  have en : g.energy z p q = g.level 0 z := by
    unfold g p q
    rw [induced_energy _ (seed.imm z),seed.gradient]
    simp [MetricData.level,induced]
  obtain ⟨az,vel⟩ := AffineSurface.flow seed z
  obtain ⟨_,hd,_,h,r⟩ := g.branch_of_energy ((induced_pos seed.imm).1 z) en az
  rw [vel,mul_div_cancel_right₀ _ az.ne'] at r
  have root0 := S.f.restrict_root ext 0 z p hd
  rw [Complex.ofReal_zero] at root0
  obtain ⟨a,b,c,_⟩ := ext z
  rw [S.lift.first,S.lift.second,pot]
  change (S.f.b (embedPoint z)*p - S.f.root 0 (embedPoint z) p) / S.f.c (embedPoint z) = -(q:ℂ) ∧
    (S.f.b (embedPoint z) + S.f.det (embedPoint z)*p / S.f.root 0 (embedPoint z) p) /
      S.f.c (embedPoint z) = (ω:ℂ)
  rw [← Complex.ofReal_neg,← h,← r]
  simp [ComplexMetric.det,a,b,c,root0,MetricData.H,MetricData.V,MetricData.det]

theorem marked_strip {s : ℝ} (seed : MarkedSeed K B ω β) (eq : S.g = induced K B)
    (pot : S.F = seed.F)
    (reg : ∀ z ∈ strip s, S.f.Good 0 z (z.1,S.P z) ∧ S.f.Good t z (z.1,S.P z) ∧
      DifferentiableAt ℂ S.P z ∧ DifferentiableAt ℂ S.Q z) :
    ∀ z ∈ strip s, S.StraightAt ω z := by
  have hol (z) (hz : z ∈ strip s) := ComplexMetric.Good.along
    (T := fun _ : Angles => 0) (Z := id) (W := fun v => (v.1,S.P v)) (x := z)
    (reg z hz).1 (differentiableAt_const _) differentiableAt_id
    (differentiableAt_fst.prodMk (reg z hz).2.2.1)
  intro z hz
  refine ⟨(reg z hz).1,(reg z hz).2.1,(reg z hz).2.2.1,?_,?_⟩
  · exact strip_identity (f := fun v => S.f.H 0 v (v.1,S.P v)) (g := fun v => -S.Q v)
      (fun v hv => (hol v hv).1) (fun v hv => (reg v hv).2.2.2.neg)
      (fun x y => (S.marked_real seed eq pot (x,y)).1) z hz
  exact strip_identity (f := fun v => S.f.V 0 v (v.1,S.P v)) (g := fun _ => ω)
    (fun v hv => (hol v hv).2.1) (fun _ _ => differentiableAt_const _)
    (fun x y => (S.marked_real seed eq pot (x,y)).2) z hz

end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton
