/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularReference

/-! # Compact energy and pitch windows over closed physical launch balls -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace PhaseData

open Contract Fields
variable {p : Poly}

def spatialSupport (θ R : ℝ) : Set GCBirth :=
  {b | b.1 ∈ Metric.closedBall (circle θ) R}

def window (p : Poly) (θ R m e₀ e₁ i₀ i₁ : ℝ) : Set GCBirth :=
  {b ∈ spatialSupport θ R | birthEnergy p m b ∈ Icc e₀ e₁ ∧
    b.2.2 / birthEnergy p m b ∈ Icc i₀ i₁}

theorem window_compact {θ R m e₀ e₁ i₀ i₁ : ℝ} (hm : 0 < m) (he : 0 < e₀)
    (he' : e₀ < e₁) (hi : 0 < i₀) (hi' : i₀ < i₁)
    (cb : ∀ x ∈ Metric.closedBall (circle θ) R, ContinuousAt (target p) x) :
    IsCompact (window p θ R m e₀ e₁ i₀ i₁) := by
  let S := window p θ R m e₀ e₁ i₀ i₁
  have closed : IsClosed S := by
    apply isClosed_of_closure_subset
    intro b hb
    have hs : IsClosed (spatialSupport θ R) := Metric.isClosed_closedBall.preimage continuous_fst
    have bs : b ∈ spatialSupport θ R := closure_minimal (show S ⊆ spatialSupport θ R from fun _ h => h.1) hs hb
    have cB : ContinuousAt (fun y : GCBirth => target p y.1) b :=
      (cb _ bs).comp (f := Prod.fst) continuousAt_fst
    have ce : ContinuousAt (birthEnergy p m) b := by
      unfold birthEnergy Kinetic.GCLittlejohn.hamiltonian
      fun_prop
    have : NeBot (𝓝[S] b) := mem_closure_iff_nhdsWithin_neBot.mp hb
    have em : birthEnergy p m b ∈ Icc e₀ e₁ :=
      isClosed_Icc.mem_of_tendsto (ce.tendsto.mono_left (nhdsWithin_le_nhds (s := S)))
        (eventually_mem_nhdsWithin.mono fun _ hy => hy.2.1)
    have cp : ContinuousAt (fun y : GCBirth => y.2.2 / birthEnergy p m y) b :=
      continuousAt_snd.snd.div ce (he.trans_le em.1).ne'
    exact ⟨bs,em,isClosed_Icc.mem_of_tendsto (cp.tendsto.mono_left (nhdsWithin_le_nhds (s := S)))
      (eventually_mem_nhdsWithin.mono fun _ hy => hy.2.2)⟩
  let a := 2*e₁/m
  have ep := he.trans he'
  have ip := hi.trans hi'
  have ha : 0 ≤ a := by unfold a; positivity
  apply ((isCompact_closedBall (circle θ) R).prod
    ((isCompact_Icc (a := -√a) (b := √a)).prod
    (isCompact_Icc (a := 0) (b := i₁*e₁)))).of_isClosed_subset closed
  intro b hb
  obtain ⟨hs,e,i⟩ := hb
  have pos := he.trans_le e.1
  have mup := (mul_pos hi pos).le.trans ((le_div_iff₀ pos).mp i.1)
  have upper := ((div_le_iff₀ pos).mp i.2).trans (mul_le_mul_of_nonneg_left e.2 ip.le)
  refine ⟨hs,(Real.sq_le ha).mp ?_,mup,upper⟩
  apply (le_div_iff₀ hm).mpr
  have h := e.2
  unfold birthEnergy Kinetic.GCLittlejohn.hamiltonian at h
  linarith [mul_nonneg mup (norm_nonneg (target p b.1))]

end PhaseData
end PlasmaLean.Circular.Construction.Flow
