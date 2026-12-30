/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltClockOrbit
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltClockJump

/-! # Corrector errors uniform in all six rates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {r : Preparation} {c e R C K : ℝ} {Ω : Set Space}
  {x : Zone r c 1} {W : Data} (l : SpatialLaunch x e R C K Ω W)
  {I : Space → Space} {η : ℝ}

include l in
theorem moving_six (i : Continuous I) (p : 0 < η) :
    ∃ A : ℝ, ∃ δ > (0:ℝ), ∃ τ > (0:ℝ),
    ∀ α : Fin 6 → ℝ, (∀ j, 0 ≤ α j) →
    ∀ t > (0:ℝ), six α * t ≤ τ →
    ∀ D H : Space → Space, Continuous D → Continuous H → fieldError D H I A ≤ δ →
      let X := angular x e W (fun j r => α j/r^3) t
      Bound (X - launch x e W) η ∧
      Bound (advect e D H X - advect e 0 I (launch x e W)) η := by
  obtain ⟨A,_,a⟩ := angular_cylinder l
  obtain ⟨B,_,b⟩ := derivative_uniform l
  obtain ⟨δ,q,j⟩ := advect_near e A R B i (half_pos p)
  obtain ⟨τ,y,k⟩ := static_six l i (half_pos p)
  refine ⟨A+1,δ,q,τ,y,?_⟩
  intro α hp t pt ht D H d h m X
  obtain ⟨u,v⟩ := k α hp t pt.le ht
  have w := j D H d h m X (angular_test l hp pt)
    (fun z m => (a _ _ z m).2) (b α hp t pt.le)
  refine ⟨u.mono (half_le_self p.le),?_⟩
  simpa only [X,sub_add_sub_cancel,add_halves] using w.add v

theorem Annular.corrector_six {ψ : Phase → ℝ} (j : Annular ψ)
    (e : ℝ) (i : Continuous I) (p : 0 < η) :
    ∃ A : ℝ, ∃ δ > (0:ℝ), ∃ τ > (0:ℝ),
    ∀ α : Fin 6 → ℝ, (∀ j, 0 ≤ α j) →
    ∀ t ≥ (0:ℝ), six α * t ≤ τ → ∀ γ > (0:ℝ),
    ∀ D H : Space → Space, Continuous D → Continuous H → fieldError D H I A ≤ δ →
      Bound (t • ψ) η ∧
      Bound (t • (jump (fun i r => α i/r^3) γ ψ - advect e D H ψ)) η := by
  have f := j.toSmooth.test
  obtain ⟨A,R,b⟩ := f.cylinder
  obtain ⟨B,_,y⟩ := f.peak
  obtain ⟨δ,q,k⟩ := advect_near e A R B i zero_lt_one
  obtain ⟨C,c,u⟩ := j.jump_six
  have w := self_bound (f.advect_mem e continuous_zero i)
  obtain ⟨τ₁,r,g₁⟩ := small_time (size ψ) p
  obtain ⟨τ₂,a,g₂⟩ := small_time (C + (1 + size (advect e 0 I ψ))) p
  refine ⟨A+1,δ,q,min τ₁ τ₂,lt_min r.1 a.1,?_⟩
  intro α hp t pt ht γ g D H d h m
  have z := (k D H d h m ψ f (fun z hz => (b z hz).2) y).add w
  rw [sub_add_cancel] at z
  have l := (self_bound f.mem).smul t
  have n := ((u α hp γ g).sub z).smul t
  rw [abs_of_nonneg pt] at l n
  have t₁ := le_mul_of_one_le_left pt (six_one hp)
  refine ⟨l.mono (g₁ t ⟨pt,t₁.trans (ht.trans (min_le_left ..))⟩),n.mono ?_⟩
  refine le_trans ?_ (g₂ _ ⟨pt.trans t₁,ht.trans (min_le_right ..)⟩)
  rw [mul_add,mul_add (six α*t),mul_left_comm t,mul_assoc (six α) t C]
  have x := w.nonneg
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right t₁ (by positivity))

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
