/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGaugeJets
public import PlasmaLean.Design.CircularStageJets

/-! # Inputs for a gauge on a moving circle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Set Real Rotation

variable {τ s r δ c ε : ℝ} {E : Plane → Plane} {k : ℕ} {Y : ℝ → Plane}

structure GaugeInput (a τ s Ω d : ℝ) (E : Plane → Plane) (X W : ℝ → Plane) : Prop where
  w : Jet 267 9 d 2 (fun t => (W (t+Ω)).1)
  q : Jet 267 9 d 2 (fun t => (W (t+Ω)).2)
  lowW : ∀ t, |(W (t+Ω)).1 - 1| ≤ a
  lowQ : Jet 9 0 1 a (fun t => (W (t+Ω)).2)
  u : Jet 267 9 d a (fun t => (fderiv ℝ E (X t) up).1)
  v : Jet 267 9 d a (fun t => (fderiv ℝ E (X t) up).2)

theorem Stage.gauge_input (st : Stage τ s r δ E k Y c) (hd : δ ≤ 1/2) (hr : r ∈ Icc 2 4)
    (hk : (2:ℝ) ≤ k) (sm : SmallError 300 ε 1 5 E) (ha : columnCost*ε ≤ δ) :
    GaugeInput δ τ s (shift τ s r) k E (embed r Y) (deriv (embed r Y)) := by
  obtain ⟨w,q,lowW,lowQ⟩ := st.tangent_jet hd hk (shift τ s r)
  obtain ⟨u,v⟩ := st.columns hd hr hk sm up (by simp [up,Prod.norm_def])
  have h : (1:ℝ) ≤ k := by linarith
  exact ⟨w,q,lowW.size,lowQ,u.weaken h le_rfl ha,v.weaken h le_rfl ha⟩

theorem GaugeInput.factor {a Ω d : ℝ} {X W : ℝ → Plane} (i : GaugeInput a τ s Ω d E X W)
    (ha : a ≤ 1/8) (ht : 2*a*(|τ|+1) ≤ 1/8) (t : ℝ) :
    |(twistColumn τ (fderiv ℝ E (X t))).2 -
      slope (W (t+Ω))*(twistColumn τ (fderiv ℝ E (X t))).1| ≤ 1/4 := by
  have hw : 1/2 ≤ |(W (t+Ω)).1| := by
    exact le_trans (by linarith [(abs_le.mp (i.lowW t)).1]) (le_abs_self _)
  have hp : |slope (W (t+Ω))| ≤ 2*a := by
    rw [slope,abs_div,div_le_iff₀ (by linarith)]
    have hq : |(W (t+Ω)).2| ≤ a := i.lowQ.size t
    nlinarith [i.lowQ.nonneg]
  have hu : |(twistColumn τ (fderiv ℝ E (X t))).1| ≤ |τ|+1 :=
    (abs_add_le τ _).trans (add_le_add le_rfl ((i.u.size t).trans (by linarith)))
  have hv : |(twistColumn τ (fderiv ℝ E (X t))).2| ≤ a := by
    simpa only [twistColumn,Prod.snd_add,zero_add] using i.v.size t
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add hv ((mul_le_mul hp hu (abs_nonneg _) (by linarith [i.lowQ.nonneg])).trans ht)).trans
    (by linarith)

end PlasmaLean.Circular.Construction.Flow.CircleEquation
