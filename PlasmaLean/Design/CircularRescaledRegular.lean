/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStageReduction

/-! # Regularity and periodicity of the scaled defect -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

variable {τ s r δ ε c : ℝ} {E : Plane → Plane} {k : ℕ} {Y : ℝ → Plane}

theorem Stage.embed_smooth (st : Stage τ s r δ E k Y c) (n : ℕ) :
    ContDiff ℝ n (embed r Y) :=
  (contDiff_id.prodMk contDiff_const).add (st.smooth n)

theorem Stage.regular (st : Stage τ s r δ E k Y c) (hd : δ ≤ 1/2)
    (hr : r ∈ Icc 2 4) (sm : SmallError 300 ε 1 5 E) :
    ContDiff ℝ 300 (rescaledDefect τ s r c E Y) ∧
      Function.Periodic (rescaledDefect τ s r c E Y) (2*π) := by
  have ce : ContDiff ℝ 300 (E ∘ embed r Y) := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    exact (sm.global _ (st.action hd hr t)).1.comp t (st.embed_smooth 300).contDiffAt
  constructor
  · have cy : ContDiff ℝ 300 Y := st.smooth 300
    have cd : ContDiff ℝ 300 (drift s (shift τ s r) Y) :=
      (contDiff_const (c := (s^2)⁻¹)).smul
        ((cy.comp (contDiff_id.add (contDiff_const (c := shift τ s r)))).sub cy)
    exact ((((contDiff_const.mul cy.snd).prodMk contDiff_const).add ce).sub cd).sub contDiff_const
  intro t
  have eq : E (embed r Y (t+2*π)) = E (embed r Y t) := by
    refine Eq.trans ?_ (sm.1 (embed r Y t))
    congr 1
    ext <;> simp [embed,st.period t]
    ring
  unfold rescaledDefect drift
  rw [eq,st.period t,add_right_comm t (2*π),st.period]

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
