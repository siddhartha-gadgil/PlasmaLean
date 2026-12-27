/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphFlightRisk
public import PlasmaLean.Design.CircularMovingGraphFlightExist
public import PlasmaLean.Design.CircularMovingGraphFlightOpposite

/-! # Diffusive exit times for symmetric redirections in a dilated magnetic field -/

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



namespace Flights
open scoped RealInnerProductSpace Classical




def Physical (X : Run) (B : Space → Space) (K : Set Space) (a : ℝ) :=
  ∀ x u, ∃ v : ℝ → Space, X x u 0 = x ∧ v 0 = u ∧ (∀ t, ‖v t‖ = ‖u‖) ∧
    (∀ t, HasDerivAt (X x u) (v t) t) ∧
    ∀ t, X x u t ∈ K → HasDerivAt v (a • cross (v t) (B (X x u t))) t

variable {X : Run} {B : Space → Space} {U K W S : Set Space} {a h k R V v p L : ℝ}

theorem physical_bound (phys : Physical X B K a) (sub : U ⊆ K)
    (lip : ∀ x ∈ K, ∀ y ∈ K, ‖B x - B y‖ ≤ k * ‖x-y‖)
    (ph : 0 < h) (pk : 0 < k) (pv : 0 < V) (cap : v ≤ V)
    {x : Space} (pr : 0 < R) (inc : ball x (2*R) ⊆ U) (small : V*h ≤ R)
    {n : ℕ} (risk : Risk X U v h n x p) :
    R^2*p ≤ n*((V*h)^2+R*(4*|a| *k*V^2*h^3)) := by
  suffices R^2*p ≤ ‖x-x‖^2 + n*((V*h)^2+R*(4*|a| *k*V^2*h^3)) by simpa using this
  apply risk.bound pr.le (by positivity)
  intro y hy u hu
  have bound (w : Space) (hw : ‖w‖ = v) (t : ℝ) (ht : t ∈ Icc 0 h) :
      X y w t ∈ U ∧ ‖X y w t-y‖ ≤ V*h := by
    obtain ⟨f,st,_,sp,dx,_⟩ := phys y w
    have e := flight_displacement ht (fun t _ => dx t)
      (fun t _ => (sp t).le.trans (hw.le.trans cap))
    rw [st] at e
    refine ⟨inc ?_,e⟩
    rw [mem_ball,dist_eq_norm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ y _).trans_lt (by linarith)
  refine ⟨fun t ht => (bound u hu t ht).1,(bound u hu h (right_mem_Icc.mpr ph.le)).2,?_⟩
  obtain ⟨f,st,init,_,dx,dv⟩ := phys y u
  obtain ⟨g,st',init',_,dy,dw⟩ := phys y (-u)
  have l := fun t ht => sub (bound u hu t ht).1
  have r := fun t ht => sub (bound (-u) (by rwa [norm_neg]) t ht).1
  have e := flight_opposite_initial ph.le pk.le (st.trans st'.symm) (init'.trans (congrArg Neg.neg init.symm))
    (fun t _ => dx t) (fun t _ => dy t) (fun t ht => dv t (l t ht)) (fun t ht => dw t (r t ht))
    (show ‖f 0‖ ≤ V by rw [init,hu]; exact cap)
    (fun t ht => by rw [dist_eq_norm]; exact lip _ (l t ht) _ (r t ht))
  rwa [st,st'] at e

end Flights
end Persist
end PlasmaLean.Circular.Construction.Flow
