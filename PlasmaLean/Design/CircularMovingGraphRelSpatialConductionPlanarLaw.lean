/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarPrior

/-! # Weak kinetic estimate at the release time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

variable (r : Realization T e M P D Z L d par angle H l r₀)
    {f : Space → ℝ}

def driftTerm (i : Fin 6) (f : Space → ℝ) (u : Cell) (φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  -(integralTest (place i f) u * ds φ z +
    integralTest (place i (fun p => Front.velocity i p * f p)) u * dx φ z)

private theorem algebra {a b c d k l x : ℝ} (p : |a| ≤ k) (q : |b| ≤ l) :
    |(-(c+d+a*x) - b*x) - (-(c+d))| ≤ (k+l)*|x| := by
  rw [show (-(c+d+a*x) - b*x) - (-(c+d)) = -((a+b)*x) by ring,abs_neg,abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add p q)) (abs_nonneg _)

/-- For a fixed smooth momentum test the bounded action includes the
full singular angular generator and the physical reaction source. -/
theorem scalar_law (i : Fin 6) (c : ContDiff ℝ ∞ f) (k : HasCompactSupport f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ →
      Line.Window T (Function.curry φ) → (∀ x, φ (T,x) = 0) →
      ∃ A : ℝ × ℝ → ℝ, Integrable A (Planar.slab T) ∧
        (∫ z, A z ∂Planar.slab T) = ∫ x, integralTest (place i f) (lineLaunch l r₀ Z x) * φ (0,x) ∧
        ∀ᵐ z ∂Planar.slab T,
          |A z - driftTerm i f (cellsOf L (linePhase r.b r.g) z) φ z| ≤ K * |φ z| := by
  have q := Change.probe_place i c k
  have h : 0 ≤ r.C := ((r.solution.bounds.phase i).2 0 0).1.trans
    ((r.solution.bounds.phase i).2 0 0).2
  obtain ⟨K,u,d₁⟩ := source_probe_bound d par r.C L h q
  obtain ⟨B,v,d₂⟩ := action_probe_bound e (D + drivenEnvelope e M P D T par) par r.C h q
    (ν := fun i p => angle i ‖p‖) r.sing
  refine ⟨B+K,add_nonneg v u,?_⟩
  intro φ p w j
  have bal := r.endpoint (place i f) q (Function.curry φ) _ _
    (Line.partials_of_test p) w j
  refine ⟨_,bal.kinetic.sub bal.source,?_,?_⟩
  · rw [integral_sub' bal.kinetic bal.source,bal.eq,add_sub_cancel_right]
    rfl
  filter_upwards [r.solution.bounds.packed,r.solution.fields r.incident] with z a b
  have g := d₂ _ a _ _ b.1 b.2
  have y := d₁ _ a
  rw [Real.norm_eq_abs] at g y
  simp only [Pi.sub_apply,Kinetic.transport,
    Change.mul_place i f (fun y => Kinetic.velocity y 2)]
  exact algebra g y

private theorem signed_cost {a b c d A B x y t : ℝ}
    (p : |a-c| ≤ A*|x|) (q : |b-d| ≤ B*|y|) (u : 0 ≤ A) (v : 0 ≤ B)
    (j : |x| ≤ t) (k : |y| ≤ t) :
    |(c-d) - (a-b)| ≤ (A+B)*t := by
  rw [show (c-d)-(a-b) = (b-d)-(a-c) by ring,add_mul]
  apply (abs_sub _ _).trans
  rw [add_comm]
  exact add_le_add (p.trans (mul_le_mul_of_nonneg_left j u))
    (q.trans (mul_le_mul_of_nonneg_left k v))

theorem paired_law (i : Fin 6) (c : ContDiff ℝ ∞ f) (k : HasCompactSupport f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h, 0 < h → 4*h ≤ T →
      ∃ A : ℝ × ℝ → ℝ, Integrable A (Planar.slab T) ∧
        (∫ z, A z ∂Planar.slab T) =
          (∫ x, integralTest (place i f) (lineLaunch l r₀ Z x) * xTest h (0,x)) ∧
        ∀ᵐ z ∂Planar.slab T,
          |weightedSlot i f (cellsOf L (linePhase r.b r.g) z) h z - A z| ≤ K * (4*h * test h z) := by
  obtain ⟨U,u,m⟩ := scalar_law r i c k
  obtain ⟨V,v,n⟩ := scalar_law r i (f:=fun p => Front.velocity i p * f p)
    ((speed_smooth i).mul c) k.mul_left
  refine ⟨U+V,add_nonneg u v,?_⟩
  intro h ph t
  obtain ⟨A,a₁,a₂,a₃⟩ := m (xTest h) (x_smooth h)
    ⟨4*h,fun s hs y l => by simp [Function.curry,xTest,off ph s hs y l]⟩
    (fun x => by simp [xTest,test_end ph t])
  obtain ⟨B,b₁,b₂,b₃⟩ := n (tTest h) (t_smooth h)
    ⟨4*h,fun s hs y l => by simp [Function.curry,tTest,off ph s hs y l]⟩
    (fun x => by simp [tTest,test_end ph t])
  refine ⟨A-B,a₁.sub b₁,?_,?_⟩
  · rw [integral_sub' a₁ b₁,a₂,b₂]
    simp [tTest]
  filter_upwards [a₃,b₃,Line.slab_interior T] with z p q j
  have S := signed_cost p q u v (x_limit ph j.1.le) (t_limit ph j.1.le)
  simp only [driftTerm,sub_neg_eq_add] at S
  exact S

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
