/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSensorRun

/-! # Finite changes of the approximations leave the measured weak limit intact -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime BoundedBox Channel)
open GraphMetric GraphMetric.LaunchCap CoilControl

open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction

variable {S L C : ℝ} {c : ℕ → Space} {s s' : Sensors} {P : Parameters}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {g : Fin 6 → Spacetime → Space → ℝ} {τ T : ℕ → ℝ} {f w : ℕ → ℝ → Total}

/-- Reconstruct the observations from the new regularized runs rather
than imposing any compatibility of the two sensors or their ceilings. -/
theorem Sample.replace {q m : Fin 6 → ℝ} {ρ M N Q R δ : ℕ → ℝ}
    {G : ℕ → ℝ → Cell → Cell} {a : ∀ n, Source q (T n) (ρ n) (M n) (N n) (Q n) (G n)}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : ℕ → MaxwellGroup.Kernel} {p : ∀ n, 0 ≤ T n} {D : ℕ → Flight.Field}
    {x₀ : ℕ → Total} {u₀ : ℕ → MaxwellGroup.State}
    {u : ∀ n, History (T n)}
    (old : Sample τ w S L C c s P F z g)
    (r : ∀ n, Pulse (a n) h m pm (k n) (p n) (D n) (δ n) (R n) (x₀ n) (u₀ n) (u n) (f n))
    (cap : ∀ n t, t ∈ Icc 0 (T n) → ∀ᵐ y ∂ν, y.2.2 ∉ closedBall 0 L → f n t y = 0)
    (box : ∀ n, M n + T n*N n ≤ s'.v.M) (fuel : ∀ n, M n ≤ P.A)
    (fast : Continuous s'.w.χ) (outer : Continuous s'.v.χ)
    (same : ∀ᶠ n in atTop, T n = τ n ∧ f n = w n) :
    ∃ Y, Sample T f S L C c s' P Y z g ∧ ∀ᶠ n in atTop, ∀ i, Y i n = F i n := by
  have make (i : Fin 6) (n : ℕ) :
      ∃ Y : Spacetime → Space → ℝ, Measurable (Function.uncurry Y) ∧
        Integrable (Function.uncurry Y) volume ∧ Represents (T n) i (f n) (Function.uncurry Y) ∧
        (∀ x v, v ∉ closedBall 0 L → Y x v = 0) ∧ (T n = τ n ∧ f n = w n → Y = F i n) := by
    by_cases j : T n = τ n ∧ f n = w n
    · exact ⟨F i n,old.meas i n,old.integrable i n,by rw [j.1,j.2]; exact old.represents i n,
        old.out i n,fun _ => rfl⟩
    obtain ⟨A,ma,ia,rep⟩ := path_representative (r n).evolution.equation.cont (T n) i
    have ms : MeasurableSet ((univ : Set Spacetime) ×ˢ closedBall (0:Space) L) :=
      MeasurableSet.univ.prod measurableSet_closedBall
    exact ⟨fun x v => trim L A (x,v),ma.indicator ms,ia.indicator ms,rep.trimmed (cap n),
      by intro x v hv; simp [trim,hv],fun e => (j e).elim⟩
  choose Y meas int rep out agree using make
  have tail : ∀ᶠ n in atTop, ∀ i, Y i n = F i n := same.mono fun n j i => agree i n j
  have tests : ∀ᵐ x ∂volume.restrict (slab S), TestsAt L (centered Y c z) g x := by
    filter_upwards [old.tests] with x j i φ cont
    refine (j i φ cont).congr' ?_
    filter_upwards [old.mono.tendsto_atTop.eventually tail] with n d
    exact congrArg (fun v : Spacetime → Space → ℝ =>
      Rel.Kernel.Local.average (Average.ν L) φ (fun a => v (move (c (z n)) a)) x) (d i).symm
  have reach : ∀ t < S, ∀ᶠ n in atTop, t ≤ T n := by
    intro t ht
    filter_upwards [same,old.reach t ht] with n eq h
    exact h.trans_eq eq.1.symm
  have obs := Observations.throughout r box fuel reach old.mono meas rep old.bound tests
  exact ⟨Y,⟨old.mono,reach,cap,meas,int,rep,out,old.bound,tests,throughout_of_slab tests,obs,
    obs.regional fast outer⟩,tail⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
