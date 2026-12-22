/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixLift
public import PlasmaLean.Design.CircularSixOrder
public import PlasmaLean.Design.CircularSixSides

/-! # Ordered invariant curves on both sides of the reference graph -/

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

def Flanks (T : Plane → Plane) (f : ℝ → ℝ) (H : ℝ ≃o ℝ) (Ω σ r : ℝ) :=
  ∃ γ D : ℝ, 0 < γ ∧ 0 < D ∧
    (∃ᶠ ω in 𝓝[>] Ω, ω/(2*π) ∈ CoilControl.retained γ 6) ∧
    (∃ᶠ ω in 𝓝[<] Ω, ω/(2*π) ∈ CoilControl.retained γ 6) ∧
    ∀ᶠ ω : ℝ in 𝓝 Ω, ω ≠ Ω → ω/(2*π) ∈ CoilControl.retained γ 6 →
      ∃ Z, LiftCurve T H (f ∘ H) ω (D*|ω-Ω|) Z ∧
        ∀ t, Z t ∈ band f r ∧ 0 < σ*(ω-Ω)*((Z t).2-f (Z t).1)

theorem flanks_at {T : Plane → Plane} {ρ : Plane → ℝ} {f : ℝ → ℝ} {H : ℝ ≃o ℝ}
    {Ω σ c r γ : ℝ} (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2*π))
    (ah : AnalyticOnNhd ℝ (fun t => H t) univ) (dh : ∀ t, H (t+2*π) = H t+2*π)
    (low : ∀ t, deriv (fun u => H u) t ∈ Icc (1/4:ℝ) 3)
    (sg : |σ| = 1) (pc : 0 < c) (pr : 0 < r)
    (dt : ∀ q ∈ band f r, DifferentiableAt ℝ T q)
    (tw : ∀ q ∈ band f r, c < σ * deriv (fun u => (T (q.1,u)).1) q.2)
    (prep : PreparedGraph (band f r) T ρ H (f ∘ H) Ω)
    (hit : IntersectionData T H (f ∘ H))
    (pg : 0 < γ) : ∃ D : ℝ, 0 < D ∧
    ∀ᶠ ω : ℝ in 𝓝 Ω, ω ≠ Ω → ω/(2*π) ∈ CoilControl.retained γ 6 →
      ∃ Z, LiftCurve T H (f ∘ H) ω (D*|ω-Ω|) Z ∧
        ∀ t, Z t ∈ band f r ∧ 0 < σ*(ω-Ω)*((Z t).2-f (Z t).1) := by
  have ai : AnalyticOnNhd ℝ (f ∘ H) univ := fun t _ => (af _ trivial).comp (ah t trivial)
  obtain ⟨D,pd,get⟩ := lift_curve (persists prep hit) pg low ai (fun t => by simp [dh,pf (H t)])
  let Y := fun t => (H t,f (H t))
  have cy : Continuous Y := H.continuous.prodMk ai.continuous
  have dy (t) : Y (t+2*π) = Y t + ((2*π,0):Plane) := by simp [Y,dh,pf (H t)]
  obtain ⟨δ,pδ,stay⟩ := stay_real (H := H) (I := f ∘ H) (band_open af.continuous r)
    (fun y => by simp [band,pf y.1]) cy dy (fun t => by simp [band,pr])
  obtain ⟨P,q,X,h,re,start⟩ := prep
  obtain ⟨_,_,_,_,_,w,_,_,_,_,_,pw,_,hol,_⟩ := start γ pg
  have rot (t : ℝ) : T (Y t) = Y (t+Ω) := by
    have e : embedPoint (T (Y t)) = embedPoint (Y (t+Ω)) := by
      rw [← h.agree,show embedPoint (Y t) = X t from (re t).symm,
        (hol t (by simp [pw])).2,← Complex.ofReal_add]
      exact re _
    simpa [embedPoint] using congrArg (fun q : Angles => (q.1.re,q.2.re)) e
  have cont : Continuous (fun ω : ℝ => D*|ω-Ω|) := by fun_prop
  have sm : ∀ᶠ ω : ℝ in 𝓝 Ω, D*|ω-Ω| < δ :=
    cont.continuousAt.eventually (gt_mem_nhds (by simp [pδ]))
  refine ⟨D,pd,?_⟩
  filter_upwards [sm,get] with ω small has
  intro ne freq
  obtain ⟨Z,l⟩ := has freq
  obtain ⟨az,dz,lo,inv,near⟩ := l
  have ins (t) := stay t _ ((near t).1.trans small.le)
  have dis := disjoint_lifts cy az.continuous dy dz rot inv ne
  have off (t) : (Z t).2 ≠ f (Z t).1 := by
    intro eq
    apply Set.disjoint_left.mp dis _ (mem_range_self t)
    refine ⟨H.symm (Z t).1,?_⟩
    simp [Y,← eq]
  have side := six_order af.continuous az.continuous dz dh sg pc pr rot dt tw inv ins off ne
  exact ⟨Z,⟨az,dz,lo,inv,near⟩,fun t => ⟨ins t,side t⟩⟩


theorem flanks {T : Plane → Plane} {ρ : Plane → ℝ} {f : ℝ → ℝ} {H : ℝ ≃o ℝ}
    {Ω σ c r η : ℝ} (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2*π))
    (ah : AnalyticOnNhd ℝ (fun t => H t) univ) (dh : ∀ t, H (t+2*π) = H t+2*π)
    (low : ∀ t, deriv (fun u => H u) t ∈ Icc (1/4:ℝ) 3)
    (sg : |σ| = 1) (pc : 0 < c) (pr : 0 < r)
    (dt : ∀ q ∈ band f r, DifferentiableAt ℝ T q)
    (tw : ∀ q ∈ band f r, c < σ * deriv (fun u => (T (q.1,u)).1) q.2)
    (prep : PreparedGraph (band f r) T ρ H (f ∘ H) Ω)
    (hit : IntersectionData T H (f ∘ H))
    (pe : 0 < η) (le : η ≤ 1) (hf : Ω/(2*π) ∈ CoilControl.retained η 3) :
    Flanks T f H Ω σ r := by
  obtain ⟨γ,pg,right,left⟩ := six_sides pe le hf
  obtain ⟨D,pd,get⟩ := flanks_at af pf ah dh low sg pc pr dt tw prep hit pg
  exact ⟨γ,D,pg,pd,right,left,get⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
