/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedWork
public import PlasmaLean.Design.CircularMovingGraphRelRetardedAngularBound

/-! # Uniform bounds on the reaction and rotation source -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (r : Pulse a h m pm k p D δ R x₀ u₀ u f)


variable {C H L S : ℝ} {b : Symbol} {K : Space → ℝ}

/-- Bounds on one whole stopped interval. The last bound only concerns
the values of the imposed winding, with no cost for derivatives. -/
structure Caps (_ : Pulse a h m pm k p D δ R x₀ u₀ u f) (C H L S : ℝ) : Prop where
  time : T ≤ S
  radius : P ≤ L
  phase : ∀ s ∈ Icc 0 T, M+s*N ≤ C
  gain : ∀ s ∈ Icc 0 T, ρ*(M+s*N)+N ≤ C
  support : ∀ s ∈ Icc 0 T, ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f s z = 0
  step : 0 < δ
  winding : ∀ s x, ‖D.val s x‖ ≤ H

variable {r}

theorem Caps.signed (cap : Caps r C H L S) {s : ℝ} (hs : s ∈ Icc 0 T) :
    let g := a.spatial s (f s) - ρ • f s
    (∀ᵐ z ∂ν, ‖g z‖ ≤ C + |ρ| * C) ∧ (∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → g z = 0) := by
  intro g
  have l := r.evolution.box s hs
  have d : Box C (a.spatial s (f s)) :=
    ((RelFiber.lift_safe ENNReal.one_ne_top a.joint a.lip a.zero a.safe).gain _ hs _ l).mono
      (cap.gain _ hs)
  have off := cap.support _ hs
  have o : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → a.spatial s (f s) z = 0 :=
    RelFiber.lift_momentum a.joint a.lip a.zero a.reach s hs _ cap.radius _ off
  have eq : ∀ᵐ z ∂ν, g z = a.spatial s (f s) z - ρ * f s z := by
    filter_upwards [Lp.coeFn_sub (a.spatial s (f s)) (ρ • f s),Lp.coeFn_smul ρ (f s)]
      with z x y
    simp only [g,x,y,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  constructor
  · filter_upwards [eq,d,l.mono (cap.phase _ hs)] with z j a₁ a₂
    rw [j]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Real.norm_of_nonneg a₁.1,Real.norm_of_nonneg a₂.1,Real.norm_eq_abs]
    exact add_le_add a₁.2 (mul_le_mul_of_nonneg_left a₂.2 (abs_nonneg _))
  filter_upwards [eq,o,off] with z j l₁ l₂ x
  rw [j,l₁ x,l₂ x,mul_zero,sub_zero]

open RelJump

theorem Caps.net (cap : Caps r C H L S) (e : Smooth b) (ck : ContDiff ℝ 1 K)
    (hk : HasCompactSupport K) {s : ℝ} (hs : s ∈ Icc 0 T) (t : ℝ) (w : Ray) :
    let ψ := rayTest K t w (multiplier m b w)
    moment ψ s (a.net h δ s (f s)) = moment ψ s (a.spatial s (f s) - ρ • f s) +
      moment ψ s ((multi h δ).generator 1 δ (f s)) := by
  intro ψ
  obtain ⟨J,cp,l⟩ := r.support
  have n := moment_int (φ := ψ) (fun i => (ray_smooth ck t w (normal_slot pm e w) i).continuous)
    (w := a.net h δ s (f s)) cp ((l _ hs).mono fun _ x v => (x v).2)
  have j := (ray_adjoint pm e h ck hk (cap.support s hs) δ t s w).1
  rw [← sub_eq_iff_eq_add]
  unfold moment
  rw [← integral_sub n j]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (a.spatial s (f s) - ρ • f s)
    ((multi h δ).generator 1 δ (f s))] with z d
  rw [Source.net,a.split,d,Pi.add_apply,add_mul,add_sub_cancel_right]

end Retarded

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
