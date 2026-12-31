/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3ParameterDomain

/-! # Holomorphic dependence of the two Fourier corrections -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

namespace Test
variable {H : ℂ → Hamiltonian} {g : Lift} {r : ℝ} (a : Test)
    (c : ∀ t ∈ ball (0:ℂ) r, Controlled (H t) (g t) a.s a.ρ a.K)
    (b : ∀ t ∈ ball (0:ℂ) r, Errors (H t) a.ω (g t) a.s a.e)
    (v : Varies H g (ball 0 r) a.s a.ρ) (j : Joint g (ball 0 r) a.s)
include c b v j

theorem family :
    Newton.Family a.scale r (fun t => terms (H t) (g t) a.ω) := by
  have h {t : ℂ} (u : t ∈ ball (0:ℂ) r) {z : Angles} (m : z ∈ strip a.s) :=
    v.joint isOpen_ball u m a.positive a.one j (fun t ht => (c t ht).toChartBounds)
  have l {t : ℂ} (u : t ∈ ball (0:ℂ) r) {z : Angles} (m : z ∈ strip a.s) :=
    differentiableAt_id.prodMk (j.center u m ((c t u).nz a.one m))
  refine ⟨fun _ u => a.valid (c _ u) (b _ u),?_,?_,?_⟩
  · intro z m t u
    have i := j.point u m
    have X := j.center u m ((c t u).nz a.one m)
    have y := (h u m).differentiableAt.comp t (l u m)
    exact ((i.snd.snd.snd.fst.sub (X.snd.snd.mul i.snd.fst)).add y).differentiableWithinAt
  · intro z m t u
    have i := j.point u m
    have y := (joint_part (h u m)).differentiableAt.comp t (l u m)
    have x := i.snd.fst.add ((differentiableAt_const (a.ω:ℂ)).mul i.snd.snd.fst)
    have l := (i.snd.snd.fst.inv ((c t u).nz a.one m))
    change DifferentiableWithinAt ℂ (fun t => (jets (H t) (g t) a.ω z).R / (g t).jac z) _ _
    simp only [div_eq_mul_inv]
    exact ((y.sub x).mul l).differentiableWithinAt
  · intro z m t u
    have i := j.point u m
    have y := (joint_part (H := fun t => part (H t)) (joint_part (h u m))).differentiableAt.comp
      t (l u m)
    have l := ((i.snd.snd.fst.pow 2).inv (pow_ne_zero 2 ((c t u).nz a.one m)))
    change DifferentiableWithinAt ℂ (fun t => part (part (H t)) (atLift (g t) z) /
      ((g t).jac z)^2) _ _
    simp only [div_eq_mul_inv]
    exact (y.mul l).differentiableWithinAt

theorem parameter :
    Separate (fun t => correct (H t) a.ω (g t)) (ball 0 r) (a.s-4*a.δ) := by
  have f := a.family c b v j
  constructor
  · intro z hz t u
    have i := j.point u (a.outer hz)
    have d := (f.xi z (a.inner hz)).differentiableAt (isOpen_ball.mem_nhds u)
    exact i.fst.add (i.snd.snd.fst.mul d)
  · intro z hz t u
    have i := j.point u (a.outer hz)
    have x := j.center u (a.outer hz) ((c t u).nz a.one (a.outer hz))
    have w := (j.W (t,z) ⟨u,a.outer hz⟩).differentiableAt.comp t
      (hasFDerivAt_prodMk_left (𝕜 := ℂ) t z).differentiableAt
    have q := isOpen_ball.mem_nhds u
    have d := (f.xi z (a.inner hz)).differentiableAt q
    have l := (f.v z (smaller (sub_le_self _ a.pos.le) (a.inner hz))).differentiableAt q
    exact ((((w.add ((x.snd.snd.mul i.snd.snd.fst).mul d)).add l).add
      ((f.beta.differentiableAt q).mul_const z.1)).add
        ((f.kappa.differentiableAt q).mul_const z.2))

end Test

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
