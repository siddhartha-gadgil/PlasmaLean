/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitPresented

/-! # Bilinear algebra of coefficients on a fixed collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth





open scoped fwdDiff



open scoped ContDiff


open scoped ShapeCoefficient


open AmbientShift


namespace Frequency

open BoundedContinuousFunction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set Space}


variable {L V : Set Space} {P : AmbientShift}
  {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {A : Space → ℝ → E} {B : Space → ℝ → F}


variable {k l : ℕ}

omit [NormedSpace ℝ E] in
theorem UniformStep.add {f g : ℕ → Space → E} (a : UniformStep k K f)
    (b : UniformStep k K g) : UniformStep k K (fun j x => f j x + g j x) := by
  obtain ⟨C,p,h⟩ := a
  obtain ⟨D,q,s⟩ := b
  exact ⟨C+D,add_nonneg p q,fun j x hx => (norm_add_le _ _).trans
    ((add_le_add (h j x hx) (s j x hx)).trans_eq (add_mul _ _ _).symm)⟩

theorem UniformStep.bilinear {f : ℕ → Space → E} {g : ℕ → Space → F}
    (M : E →L[ℝ] F →L[ℝ] G) (a : UniformStep k K f)
    (b : UniformStep l K g) : UniformStep (k+l) K (fun j x => M (f j x) (g j x)) := by
  obtain ⟨C,p,h⟩ := a
  obtain ⟨D,q,s⟩ := b
  refine ⟨‖M‖*C*D,by positivity,fun j x hx => ?_⟩
  have u := dyStep_pos j
  exact (M.le_opNorm₂ _ _).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_left (h j x hx) (norm_nonneg M))
      (s j x hx) (norm_nonneg _) (by positivity)).trans_eq (by rw [pow_add]; ring))

theorem UniformStep.product (m : ℕ) (M : E →L[ℝ] F →L[ℝ] G)
    (A : ℕ → Space → ℝ → E) (v : ℕ → Space → ℝ → F)
    (p : ∀ a b : ℕ, a+b=m → UniformStep k K (fun j x =>
      M (Δ_[dyStep j] ^[a] (A j x) 0) (Δ_[dyStep j] ^[b] (v j x) (a • dyStep j)))) :
    UniformStep k K (fun j x => Δ_[dyStep j] ^[m] (fun t => M (A j x t) (v j x t)) 0) := by
  induction m generalizing A v with
  | zero => simpa using p 0 0 rfl
  | succ m ih =>
    have x := ih A (fun j x => Δ_[dyStep j] (v j x)) (by
      intro a b e
      simpa only [Function.iterate_succ_apply] using p a (b+1) (by omega))
    have y := ih (fun j x => Δ_[dyStep j] (A j x)) (fun j x t => v j x (t+dyStep j)) (by
      intro a b e
      simpa only [Function.iterate_succ_apply,fwdDiff_iter_comp_add,add_smul,one_smul]
        using p (a+1) b (by omega))
    have eq (j) (z) : Δ_[dyStep j] (fun t => M (A j z t) (v j z t)) =
        (fun t => M (A j z t) (Δ_[dyStep j] (v j z) t)) +
        (fun t => M (Δ_[dyStep j] (A j z) t) (v j z (t+dyStep j))) := by
      funext t
      simp only [fwdDiff,Pi.add_apply,map_sub,sub_apply]
      abel
    simp only [Function.iterate_succ_apply,eq,fwdDiff_iter_add,Pi.add_apply]
    exact x.add y


def RegularPart (V : Set Space) (A : Space → ℝ → E) :=
  ∀ k r : ℕ, k+r ≤ 19 → UniformStep k V
    (fun j x => Δ_[dyStep j] ^[k] (A x) (r • dyStep j))

theorem RegularPart.smooth (cp : IsCompact V) (c : ContDiff ℝ 19 (Function.uncurry A)) :
    RegularPart V A := by
  intro k r h
  exact uniform_delta cp (fun t => c.continuous.comp
    (continuous_id.prodMk (continuous_const (y := t)))) (fun _ _ =>
      (c.of_le (by exact_mod_cast (show k ≤ 19 by omega))).contDiffAt) r

theorem RegularPart.bilinear
    (M : E →L[ℝ] F →L[ℝ] G) (a : RegularPart K A) (b : RegularPart K B) :
    RegularPart K (fun x t => M (A x t) (B x t)) := by
  intro k r hk
  have H := UniformStep.product (K := K) (k := k) k M
    (fun j x t => A x (t+r • dyStep j)) (fun j x t => B x (t+r • dyStep j))
  simp only [fwdDiff_iter_comp_add,zero_add,← add_smul] at H
  have eq (x : Space) (z h : ℝ) :
      Δ_[h] ^[k] (fun t => M (A x (t+z)) (B x (t+z))) 0 =
      Δ_[h] ^[k] (fun t => M (A x t) (B x t)) z := by
    rw [fwdDiff_iter_comp_add (f := fun t => M (A x t) (B x t)),zero_add]
  simp_rw [eq] at H
  apply H
  intro i l e
  subst k
  exact UniformStep.bilinear M (a i r (by omega)) (b l (i+r) (by omega))

variable {f : AmbientField E} {g : AmbientField F} {z : AmbientField G}

theorem ActiveField.bilinear (cp : IsCompact L) (M : E →L[ℝ] F →L[ℝ] G)
    (a : ActiveField L V P f) (b : ActiveField L V P g)
    (e : ∀ x, z x = M (f x) (g x)) : ActiveField L V P z := by
  have h := a.limit.bilinear cp M b.limit
  have s := RegularPart.bilinear (A := fun x t => f (P.move t x))
    (B := fun x t => g (P.move t x)) M (K := V) a.away b.away
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [show ⇑z = _ from funext e]
    exact (M.contDiff.comp a.base.smooth).clm_apply b.base.smooth
  · obtain ⟨u,hu⟩ := a.base.fixed
    obtain ⟨v,hv⟩ := b.base.fixed
    exact ⟨M u v,fun x hx => by rw [e,hu x hx,hv x hx]⟩
  · simp_rw [e]
    exact h.cost
  · simp_rw [e]
    exact s

theorem ActiveField.constant (cp : IsCompact L) (cv : IsCompact V)
    (a : E) : ActiveField L V P (BoundedContinuousFunction.const _ a) :=
  ⟨⟨contDiff_const,a,fun _ _ => rfl⟩,
    (LimitedProfile.smooth (A := fun _ _ => a) cp contDiff_const).cost,
    RegularPart.smooth (A := fun _ _ => a) cv contDiff_const⟩

theorem ActiveField.linear (cp : IsCompact L) (cv : IsCompact V) (M : E →L[ℝ] G)
    (a : ActiveField L V P f) (e : ∀ x, z x = M (f x)) : ActiveField L V P z := by
  refine ActiveField.bilinear cp ((ContinuousLinearMap.lsmul ℝ ℝ).flip.comp M)
    a (ActiveField.constant cp cv (1:ℝ)) (fun x => ?_)
  exact (e x).trans (one_smul ℝ _).symm

theorem ActiveField.of_graph {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : X →ₗ[ℝ] (Space → Space)) (cp : IsCompact L) (cv : IsCompact V)
    (fix : ∀ t x, x ∉ L → D t x = 0) {u : X}
    (cu : ContDiff ℝ 15 (D u)) (away : ∀ x ∈ V, ContDiffAt ℝ ∞ (D u) x)
    (energy : Summable (fun j : ℕ => ((2:ℝ)^j)^(2*18+1) *
      motionEnergy (shiftedMotion P (D u) 19 j)))
    {J : ShapeCoefficient} (e : ∀ x, J x = GraphMetric.jac D u x) :
    ActiveField L V P J := by
  have c : ContDiff ℝ 14 (GraphMetric.jac D u) :=
    (contDiff_id.add cu).fderiv_right (by norm_num)
  have h : HasCompactSupport (D u) :=
    .of_support_subset_isCompact cp (fun x hx => by by_contra a; exact hx (fix u x a))
  have r := P.graphJac_profile D cp (by norm_num : 18 ≤ 2*14) (by norm_num; exact cu) h energy
  refine ⟨⟨?_,ContinuousLinearMap.id ℝ Space,?_⟩,?_,?_⟩
  · rw [show ⇑J = _ from funext e]
    simpa using c
  · intro x hx
    have z : (fun y => y + D u y) =ᶠ[𝓝 x] id := by
      filter_upwards [cp.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp [fix u y hy]
    rw [e,GraphMetric.jac,z.fderiv_eq,fderiv_id]
  · simp_rw [e]; exact r.limit.cost
  · simp_rw [e]
    intro k a _
    exact uniform_delta (A := fun x t => GraphMetric.jac D u (P.move t x))
      cv r.cont (fun x hx => by
        have d : ContDiffAt ℝ ∞ (GraphMetric.jac D u) (P.move 0 x) := by
          rw [P.zero]
          exact (contDiffAt_id.add (away x hx)).fderiv_right (by simp)
        exact (d.comp (f := fun p : Space × ℝ => P.move p.2 p.1) (x,0)
          (P.smooth.comp (contDiff_snd.prodMk contDiff_fst)).contDiffAt).of_le (by simp)) a
