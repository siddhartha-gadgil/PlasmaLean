/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixClosePair
public import PlasmaLean.Design.CircularSixInterpolate

/-! # Lipschitz comparison up to translation on a common complex strip -/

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

theorem compare_pair {T : Plane → Plane} {ρ : Plane → ℝ} {f : ℝ → ℝ} {H : ℝ ≃o ℝ}
    {Ω σ c r γ : ℝ} (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2*π))
    (ah : AnalyticOnNhd ℝ (fun t => H t) univ) (dh : ∀ t, H (t+2*π) = H t+2*π)
    (low : ∀ t, deriv (fun u => H u) t ∈ Icc (1/4:ℝ) 3)
    (pc : 0 < c) (pr : 0 < r)
    (dt : ∀ q ∈ band f r, DifferentiableAt ℝ T q)
    (tw : ∀ q ∈ band f r, c < σ * deriv (fun u => (T (q.1,u)).1) q.2)
    (prep : PreparedGraph (band f r) T ρ H (f ∘ H) Ω)
    (hit : IntersectionData T H (f ∘ H)) (pg : 0 < γ) :
    ∃ b D ε A : ℝ, 0 < A ∧ 0 < b ∧ 0 < D ∧ 0 < ε ∧ ∀ᶠ p : Plane in 𝓝 (Ω,Ω),
      p.1/(2*π) ∈ CoilControl.retained γ 6 → p.2/(2*π) ∈ CoilControl.retained γ 6 →
      let L := fun ω => StripLift T H (f ∘ H) ω ε b
      (∃ Y, L p.1 Y ∧ ∀ z : ℂ, |z.im| < b → ‖deriv Y z‖ ≤ A) ∧ (∃ Z, L p.2 Z) ∧
      ∀ Y Z, L p.1 Y → L p.2 Z → ∃ v : ℝ, ∀ z : ℂ, |z.im| < b →
        ‖Z (z+v)-Y z‖ ≤ D*|p.2-p.1| := by
  have ai : AnalyticOnNhd ℝ (f ∘ H) univ := fun t _ => (af _ trivial).comp (ah t trivial)
  let X := fun t => (H t,f (H t))
  have cx : Continuous X := H.continuous.prodMk ai.continuous
  have dx (t) : X (t+2*π) = X t + ((2*π,0):Plane) := by simp [X,dh,pf (H t)]
  obtain ⟨ε,pe,stay⟩ := stay_real (H := H) (I := f ∘ H) (band_open af.continuous r)
    (fun y => by simp [band,pf y.1]) cx dx (fun t => by simp [band,pr])
  obtain ⟨b,D,A,pa,pb,pD,get⟩ := close_pair prep hit ah ai dh (fun t => by simp [dh,pf (H t)]) low pg pe
  have same {Y Z : ℂ → Angles} {ω : ℝ} (freq : ω/(2*π) ∈ CoilControl.retained γ 6)
      (y : StripLift T H (f ∘ H) ω ε b Y) (z : StripLift T H (f ∘ H) ω ε b Z) :
      ∃ v : ℝ, ∀ u : ℂ, |u.im| < b → Y u = Z (u+v) := by
    obtain ⟨v,eq⟩ := y.1.unique_shift z.1 (CoilControl.retained_irrational pg freq) pc dt tw
      (fun t => stay t _ ((y.1.2.2.2.2 t).1)) (fun t => stay t _ ((z.1.2.2.2.2 t).1))
    exact ⟨v,translate_unique y.2.1 z.2.1 y.2.2 z.2.2 eq⟩
  refine ⟨b,D,ε,A,pa,pb,pD,pe,?_⟩
  filter_upwards [get] with p pair
  intro f₁ f₂ L
  obtain ⟨A,B,ha,hb,sl,bd⟩ := pair f₁ f₂
  refine ⟨⟨A,ha,fun u hu => (sl u hu).1⟩,⟨B,hb⟩,?_⟩
  intro Y Z y z
  obtain ⟨s,hs⟩ := same f₁ y ha
  obtain ⟨t,ht⟩ := same f₂ hb z
  refine ⟨s+t,?_⟩
  intro u hu
  have mem : |(u+s).im| < b := by simpa using hu
  rw [hs u hu,Complex.ofReal_add,← add_assoc,← ht _ mem]
  exact bd _ mem

end Persist

end PlasmaLean.Circular.Construction.Flow
