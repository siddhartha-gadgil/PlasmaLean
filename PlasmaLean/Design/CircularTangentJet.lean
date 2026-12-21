/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJetComposition

/-! # Tangent derivative bounds under translation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

variable {τ s r δ ε c : ℝ} {E : Plane → Plane} {k : ℕ} {Y : ℝ → Plane}

theorem Jet.shift {n l : ℕ} {d A : ℝ} {f : ℝ → ℝ} (a : Jet n l d A f) (Ω : ℝ) :
    Jet n l d A (fun t => f (t+Ω)) := by
  refine ⟨a.smooth.comp (contDiff_id.add (contDiff_const (c := Ω))),?_,?_⟩
  · intro t
    dsimp only
    rw [add_right_comm,a.period]
  intro j hj t
  rw [iteratedDeriv_comp_add_const]
  exact a.bound j hj _

private theorem projected (st : Stage τ s r δ E k Y c) (hk : (2:ℝ) ≤ k)
    (L : Plane →L[ℝ] ℝ) (hL : ∀ x, ‖L x‖ ≤ ‖x‖) :
    Jet 267 9 k 1 (fun t => L (deriv Y t)) ∧ Jet 9 0 1 δ (fun t => L (deriv Y t)) := by
  have eq : (fun t => L (deriv Y t)) = deriv (L ∘ Y) := by
    simpa only [iteratedDeriv_one,Function.comp_def] using (iterated_linear L 1 (st.smooth 1)).symm
  have p : Function.Periodic (L ∘ Y) (2*π) := fun t => congrArg L (st.period t)
  rw [eq]
  constructor
  · apply Jet.deriv
    refine ⟨L.contDiff.comp (st.smooth _),p,?_⟩
    intro j _ t
    rw [iterated_linear L j (st.smooth j),Function.comp_apply,one_mul]
    exact (hL _).trans ((st.high j t).trans (pow_le_pow_right₀ (by linarith) (by omega)))
  · apply Jet.deriv
    refine ⟨L.contDiff.comp (st.smooth _),p,?_⟩
    intro j hj t
    rw [iterated_linear L j (st.smooth j),Function.comp_apply,one_pow,mul_one]
    exact (hL _).trans ((st.low j (by omega) t).trans (sub_le_self _ (by positivity)))

theorem Stage.tangent_jet (st : Stage τ s r δ E k Y c) (_hd : δ ≤ 1/2) (hk : (2:ℝ) ≤ k)
    (Ω : ℝ) :
    let W := deriv (embed r Y)
    Jet 267 9 k 2 (fun t => (W (t+Ω)).1) ∧ Jet 267 9 k 2 (fun t => (W (t+Ω)).2) ∧
    Jet 9 0 1 δ (fun t => (W (t+Ω)).1-1) ∧ Jet 9 0 1 δ (fun t => (W (t+Ω)).2) := by
  have eq (t : ℝ) : deriv (embed r Y) t = (1,0) + deriv Y t := by
    have dy := ((st.smooth 1).differentiable (by simp) t).hasDerivAt
    exact (st.tangent.1 t).unique (((hasDerivAt_id' t).prodMk (hasDerivAt_const t r)).add dy)
  obtain ⟨a,b⟩ := projected st hk (ContinuousLinearMap.fst ℝ ℝ ℝ) norm_fst_le
  obtain ⟨c,d⟩ := projected st hk (ContinuousLinearMap.snd ℝ ℝ ℝ) norm_snd_le
  have h : (1:ℝ) ≤ k := by linarith
  simp only [eq,Prod.fst_add,Prod.snd_add,zero_add,add_sub_cancel_left]
  refine ⟨?_,(c.weaken h le_rfl (by linarith)).shift Ω,b.shift Ω,d.shift Ω⟩
  exact (((Jet.const 1 h).add a).weaken h le_rfl (by norm_num)).shift Ω

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
