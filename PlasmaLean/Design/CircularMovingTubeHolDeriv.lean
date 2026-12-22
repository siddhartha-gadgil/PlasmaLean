/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTubeHol

/-! # Analytic identities for the moving Hamiltonian pencil -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric JetData Setup
open scoped Interval

namespace MetricSheet
variable {t m M β : ℝ} {S T : MetricSheet t m M β} {z w : Angles}
    {q : Plan} {x y D A B J Q : ℝ}



theorem HolAt.anchor (h : S.HolAt z w) (h₀ : S.HolAt z (w.1,0)) (a : ℝ) :
    DifferentiableAt ℂ (S.anchorH a z) w ∧ DifferentiableAt ℂ (S.anchorV a z) w ∧
    fderiv ℂ (S.anchorH a z) w (0,1) = S.anchorV a z w ∧
    fderiv ℂ (S.anchorV a z) w (0,1) = S.bend z w := by
  obtain ⟨dh,dv,eh,ev⟩ := h.deriv
  obtain ⟨dh₀,dv₀,_⟩ := h₀.deriv
  let pr := fun u : Angles => (u.1,(0:ℂ))
  have dp : HasFDerivAt pr ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod 0) w :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_const _ _)
  have b := (dv₀.hasFDerivAt.comp w (f := pr) dp).const_sub (a:ℂ)
  have u := (dh.hasFDerivAt.sub (dh₀.hasFDerivAt.comp w (f := pr) dp)).add
    (hasFDerivAt_snd.mul b)
  have v := dv.hasFDerivAt.add b
  refine ⟨u.differentiableAt,v.differentiableAt,?_,?_⟩
  · change fderiv ℂ (S.H z - S.H z ∘ pr + Prod.snd * (fun y => (a:ℂ)-(S.V z ∘ pr) y)) w (0,1) = _
    rw [u.fderiv]
    simp [anchorV,pr,eh,show ((0,0):Angles) = 0 from rfl]
  · change fderiv ℂ (S.V z + (fun y => (a:ℂ)-(S.V z ∘ pr) y)) w (0,1) = _
    rw [v.fderiv]
    simp [ev]
    exact map_zero _

namespace Comparison

variable (d : S.Comparison T q x y D A B J Q)

theorem ind (u : ℂ) (z : Angles) (a : ℂ) :
    d.pair.setup.H u (a,z.2) = d.pair.setup.H u z ∧
    d.pair.setup.V u (a,z.2) = d.pair.setup.V u z := ⟨rfl,rfl⟩

theorem deriv (u : ℂ) (s : S.HolAt z w) (k : T.HolAt z w) (h : S.HolAt z (w.1,0)) :
    DifferentiableAt ℂ (d.pair.setup.H u z) w ∧ DifferentiableAt ℂ (d.pair.setup.V u z) w ∧
    fderiv ℂ (d.pair.setup.H u z) w (0,1) = d.pair.setup.V u z w ∧
    fderiv ℂ (d.pair.setup.V u z) w (0,1) =
      pencil ((x-y)/D) (S.bend z w) (T.bend z w) (S.bend z w) u := by
  obtain ⟨p,v,a,b⟩ := s.deriv
  obtain ⟨p',v',a',b'⟩ := k.deriv
  obtain ⟨p₀,v₀,a₀,b₀⟩ := s.anchor h (y-D)
  let r := (x-y)/D
  refine ⟨pencilField_diff r u z p p' p₀,pencilField_diff r u z v v' v₀,?_,?_⟩
  · exact (pencilField_deriv r u z p p' p₀ (0,1)).trans (by rw [a,a',a₀]; rfl)
  · exact (pencilField_deriv r u z v v' v₀ (0,1)).trans (by rw [b,b',b₀])

theorem twist_eq (u : ℂ) {v : State5} (s : S.HolAt z (position v)) (k : T.HolAt z (position v))
    (h : S.HolAt z (v.1,0)) :
    d.pair.setup.twist u z v =
      pencil ((x-y)/D) (S.bend z (position v)) (T.bend z (position v)) (S.bend z (position v)) u /
        v.2.2.1^2 := by
  rw [Setup.twist,(d.deriv u s k h).2.2.2]

end Comparison

end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton
