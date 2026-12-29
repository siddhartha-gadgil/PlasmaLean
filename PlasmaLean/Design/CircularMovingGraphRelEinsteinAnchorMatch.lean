/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorSecant

/-! # Simultaneous retained cancellation with an arbitrary central frequency offset -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

variable {η γ δ a b D C r R m M t β : ℝ}
    {S : ℝ → MetricSheet t m M β}

structure Window (S : ℝ → MetricSheet t m M β) (η γ δ a b D C r R : ℝ) : Prop where
  retained_param : 0 < γ
  budget : 8192 * threeRatio D C r R (1/2) 2 m M * γ ≤ min η 1
  size : 0 < δ
  central : (S a).U.HasPeriod b 0
  scale : 0 < D
  slope : C*D < r
  width : 2*δ ≤ D
  lower : 0 < m
  upper : 0 < M
  test : ∀ f ∈ threeWindow γ δ b, ∀ x ∈ threeWindow γ δ a, ∀ y ∈ threeWindow γ δ a,
    y < x → Secant (S y) (S x) D C r R f x y

def period (S : ℝ → MetricSheet t m M β) (z : Plane) :=
  (S z.1).relative.period z.2 - -β

namespace Window
variable (d : Window S η γ δ a b D C r R)
include d

theorem right (hp : 0 < η) (ha : a ∈ retained η 3) :
    a ∈ threeWindow γ δ a ∧ ∃ z ∈ threeWindow γ δ a, a < z := by
  have ratio : 1 ≤ threeRatio D C r R (1/2) 2 m M := by
    let u := min (r-C*D) (1/(M*2^2))
    let v := max u (max (R+C*D) (1/(m*(1/2)^2)))
    change 1 ≤ 2*v/u
    have pM := d.upper
    have pu : 0 < u := lt_min (sub_pos.mpr d.slope) (by positivity)
    have uv : u ≤ v := le_max_left _ _
    rw [le_div_iff₀ pu]
    linarith
  exact window_neighbor hp ha d.retained_param
    (by nlinarith only [ratio,d.budget,d.retained_param]) d.size

theorem close {x y : ℝ} (hx : x ∈ threeWindow γ δ a) (hy : y ∈ threeWindow γ δ a) :
    x-y ≤ D := by
  have dx : |x-a| ≤ δ := hx.2
  have dy : |y-a| ≤ δ := hy.2
  linarith only [(abs_le.mp dx).2,(abs_le.mp dy).1,d.width]

theorem analytic (hp : 0 < η) (ha : a ∈ retained η 3)
    {x f : ℝ} (hx : x ∈ threeWindow γ δ a) (hf : f ∈ threeWindow γ δ b) :
    (S x).relative.AnalyticPeriod f ((S x).relative.period f) := by
  obtain ⟨ma,z,mz,az⟩ := d.right hp ha
  rcases lt_or_ge a x with e|e
  · exact ((d.test f hf x hx a ma e).realize d.lower d.upper (d.close hx ma)).2.1
  exact ((d.test f hf z mz x hx (e.trans_lt az)).realize d.lower d.upper (d.close mz hx)).1

theorem pencil {f : ℝ} (hf : f ∈ threeWindow γ δ b) :
    PencilFamily D C r R (fun x => (S x).relative.period f) (threeWindow γ δ a) := by
  intro x hx y hy lt
  exact ⟨d.close hx hy,((d.test f hf x hx y hy lt).realize d.lower d.upper (d.close hx hy)).2.2⟩

theorem choose (hp : 0 < η) (ha : a ∈ retained η 3) (hb : b ∈ retained η 3) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (∃ x ∈ Ioo a (a+h), ∃ y ∈ Ioo b (b+h), ThreeMatched γ δ a b (period S) x y) ∧
      (∃ x ∈ Ioo (a-h) a, ∃ y ∈ Ioo (b-h) b, ThreeMatched γ δ a b (period S) x y) := by
  exact target_match (B := fun z => (S z.1).relative.period z.2) hp ha hb d.retained_param
    d.budget d.size ((S a).relative.period_eq d.lower d.upper ((S a).central d.central))
    d.scale d.slope d.lower d.upper (fun _ hf => d.pencil hf)
    (fun x hx => ⟨_,_,(S x).relative.U,fun _ hf =>
      (S x).relative.of_analytic (d.analytic hp ha hx hf)⟩)

theorem restore (hp : 0 < η) (ha : a ∈ retained η 3) {x y : ℝ}
    (e : ThreeMatched γ δ a b (period S) x y) :
    (S x).absolute.AnalyticPeriod y 0 := by
  apply (S x).restore
  rw [← show (S x).relative.period y = -β from sub_eq_zero.mp e.cancel]
  exact d.analytic hp ha e.mem.1 e.mem.2

end Window


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
