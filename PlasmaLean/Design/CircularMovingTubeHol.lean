/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingUniform

/-! # Analytic identities for the moving Hamiltonian pencil -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric JetData Setup
open scoped Interval

namespace MetricSheet
variable {t m M β : ℝ} {S T : MetricSheet t m M β} {z w : Angles}
    {q : Plan} {x y D A B J Q : ℝ}


def bend (S : MetricSheet t m M β) (z w : Angles) :=
  S.f.Q t z (w.1,w.2 + S.P (w.1,z.2))

structure HolAt (S : MetricSheet t m M β) (z w : Angles) : Prop where
  good : S.f.Good t z (w.1,w.2 + S.P (w.1,z.2))
  dp : DifferentiableAt ℂ S.P (w.1,z.2)
  dq : DifferentiableAt ℂ S.Q (w.1,z.2)

structure Periodic (S : MetricSheet t m M β) : Prop where
  f : S.f.Periodic
  P : ∀ u v, S.P (u+2*π,v) = S.P (u,v) ∧ S.P (u,v+2*π) = S.P (u,v)
  Q : ∀ u v, S.Q (u+2*π,v) = S.Q (u,v) ∧ S.Q (u,v+2*π) = S.Q (u,v)

theorem HolAt.along {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Z W : E → Angles} {p : E} (h : S.HolAt (Z p) (W p))
    (dz : DifferentiableAt ℂ Z p) (dw : DifferentiableAt ℂ W p) :
    DifferentiableAt ℂ (fun u => S.H (Z u) (W u)) p ∧
    DifferentiableAt ℂ (fun u => S.V (Z u) (W u)) p ∧
    DifferentiableAt ℂ (fun u => S.bend (Z u) (W u)) p := by
  have a := dw.fst.prodMk dz.snd
  have v := dw.fst.prodMk (dw.snd.add (h.dp.comp p a))
  obtain ⟨i,j,k⟩ := ComplexMetric.Good.along (T := fun _ => (t:ℂ)) h.good
    (by fun_prop) dz v
  exact ⟨(h.dq.comp p a).add i,j,k⟩

theorem HolAt.deriv (h : S.HolAt z w) :
    DifferentiableAt ℂ (S.H z) w ∧ DifferentiableAt ℂ (S.V z) w ∧
    fderiv ℂ (S.H z) w (0,1) = S.V z w ∧ fderiv ℂ (S.V z) w (0,1) = S.bend z w := by
  obtain ⟨i,j,_⟩ := HolAt.along (Z := fun _ => z) (W := id) (p := w) h
    (by fun_prop) (by fun_prop)
  obtain ⟨a,b⟩ := h.good.fixed
  obtain ⟨c,d⟩ := h.good.deriv a b
  refine ⟨i,j,?_,?_⟩
  all_goals
    have l : HasDerivAt (fun u : ℂ => (w.1,w.2+u)) (0,1) 0 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).const_add _)
    have n : HasDerivAt (fun u : ℂ => (w.1,w.2+u+S.P (w.1,z.2))) (0,1) 0 :=
      (hasDerivAt_const _ _).prodMk (((hasDerivAt_id' _).const_add _).add_const _)
    have line {F : Angles → ℂ} {g : ℂ → Angles} (e : DifferentiableAt ℂ F (g 0))
        (l : HasDerivAt g (0,1) 0) :
        HasDerivAt (fun u => F (g u)) (fderiv ℂ F (g 0) (0,1)) 0 :=
      e.hasFDerivAt.comp_hasDerivAt _ l
  · have u := line (F := S.H z) (by simpa using i) l
    have v := (line (F := S.f.H t z) (by simpa using a) n).const_add (S.Q (w.1,z.2))
    simp only [add_zero] at u v
    exact u.unique v |>.trans c
  · have u := line (F := S.V z) (by simpa using j) l
    have v := line (F := S.f.V t z) (by simpa using b) n
    simp only [add_zero] at u v
    exact u.unique v |>.trans d

end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton
