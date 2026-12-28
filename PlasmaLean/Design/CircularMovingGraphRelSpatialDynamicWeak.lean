/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDynamicControls

/-! # Weak formulation on the physical core of classical motions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

open Bath.Burn.Rel.Mild.Pulse.Spatial Stress
namespace Dilated

private theorem test_derivative {R : Type} [NormedAddCommGroup R] [InnerProductSpace ℝ R]
    {f : ℝ → R} {t : ℝ} {v : R} (h : HasDerivAt f v t) (w : R) :
    HasDerivAt (fun s => ⟪w,f s⟫) ⟪w,v⟫ t := by
  simpa only [inner_zero_left,add_zero] using (hasDerivAt_const t w).inner ℝ h

/-- Continuous right hand side and scalar equations against a dense set of
time-independent test vectors suffice to recover the Hilbert-space equation. -/
private theorem dense_derivative {R A : Type} [NormedAddCommGroup R] [InnerProductSpace ℝ R]
    [CompleteSpace R] {p : A → R} (hp : DenseRange p) {f g : ℝ → R} (cg : Continuous g)
    (h : ∀ a t, HasDerivAt (fun s => ⟪p a,f s⟫) ⟪p a,g t⟫ t) :
    ∀ t, HasDerivAt f (g t) t := by
  let F (t : ℝ) := (∫ s in (0:ℝ)..t, g s) + f 0
  have d (t) : HasDerivAt F (g t) t :=
    (intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable 0 t)
      (cg.stronglyMeasurableAtFilter _ _) cg.continuousAt).add_const _
  have a (b : A) (t : ℝ) : ⟪p b,f t⟫ = ⟪p b,F t⟫ := by
    have e (s) : HasDerivAt (fun r => ⟪p b,f r⟫ - ⟪p b,F r⟫) 0 s := by
      simpa only [sub_self] using! (h b s).sub (test_derivative (d s) (p b))
    have k := is_const_of_deriv_eq_zero (fun s => (e s).differentiableAt)
      (fun s => (e s).deriv) t 0
    simpa only [F,intervalIntegral.integral_same,zero_add,sub_self,sub_eq_zero] using k
  have e : f = F := by
    funext t
    apply ext_inner_left ℝ
    intro x
    exact congrFun (hp.equalizer (g := fun y => ⟪y,f t⟫) (h := fun y => ⟪y,F t⟫)
      (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
      (funext fun b => a b t)) x
  rw [e]
  exact d

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    {u : WallData v H pulsePermeability p q b i o U V D W Ψ C}
    {ρ σ γ : ℝ} {s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1}
    (e : Evolution u s) {L ε : ℝ} (pl : 0 < L)

/-- Physical weak equations. The test motions are classical and the two
derivatives are scalar. The restoring force is the negative polarization of
the SI potential, whose agreement with the physical wall form on all
classical displacements is `Represents.energy`. -/
structure Weak (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1) (pl : 0 < L)
    (x : s.V) (y : Velocity v L) (f : ℝ → s.V) (g : ℝ → Velocity v L) : Prop where
  u_zero : f 0 = x
  w_zero : g 0 = y
  cu : Continuous f
  cw : Continuous g
  du : ∀ a : Motion i o Ψ, ∀ t,
    HasDerivAt (fun r => ⟪displacement s pl (s.i a),displacement s pl (f r)⟫)
      ⟪displacement s pl (s.i a),g t⟫ t
  dw : ∀ a : Motion i o Ψ, ∀ t,
    HasDerivAt (fun r => ⟪displacement s pl (s.i a),g r⟫)
      ((potential s L (f t - s.i a) - potential s L (f t + s.i a))/4) t

theorem force (x h : s.V) :
    (potential s L (x-h) - potential s L (x+h))/4 =
      ⟪h,L^3 • (-x + s.j.adjoint (s.j x))⟫ := by
  rw [potential,potential,map_add,map_sub,norm_sub_sq_real,norm_sub_sq_real,
    norm_add_sq_real,norm_add_sq_real,real_inner_smul_right,inner_add_right,inner_neg_right,
    ContinuousLinearMap.adjoint_inner_right,real_inner_comm h x,real_inner_comm (s.j h) (s.j x)]
  ring

theorem weak_iff (x : s.V) (y : Velocity v L) (f : ℝ → s.V) (g : ℝ → Velocity v L) :
    Weak s pl x y f g ↔ ∀ t, orbit e pl t (x,y) = (f t,g t) := by
  rw [← characterization]
  constructor
  · intro w
    refine ⟨w.u_zero,w.w_zero,w.cu,w.cw,?_,?_⟩
    · exact dense_derivative (f := fun t => displacement s pl (f t))
        ((embedding e pl).2.comp s.dense (displacement s pl).continuous) w.cw w.du
    refine dense_derivative s.dense (g := fun t => L^3 • (-f t + s.j.adjoint (s.j (f t))))
      ((w.cu.neg.add (s.j.adjoint.continuous.comp (s.j.continuous.comp w.cu))).const_smul _)
      (fun a t => ?_)
    have h := w.dw a t
    rw [force] at h
    simp only [ContinuousLinearMap.adjoint_inner_right]
    exact h
  intro h
  refine ⟨h.u_zero,h.w_zero,h.cu,h.cw,fun a t => test_derivative (h.du t) _,?_⟩
  intro a t
  have d := test_derivative (h.dw t) (s.i a)
  rw [force]
  simp only [ContinuousLinearMap.adjoint_inner_right] at d ⊢
  exact d

end Dilated
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
