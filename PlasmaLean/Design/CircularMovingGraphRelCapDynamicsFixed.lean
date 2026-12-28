/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapStopDilated
public import PlasmaLean.Design.CircularMovingGraphRelCapDynamicsStopped

/-! # Weak evolution on a fixed finite winding -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}

variable {d : 0 ≤ P.A+T*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
    {h : ∀ i, Measurable (rate i)} {Λ δ ε : ℕ → ℝ}
    {k : ℕ → MaxwellGroup.Kernel} {S C₀ : ℝ}

open PlanarCap Rel.Mild.Pulse
variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

variable {Λ₀ amp : ℝ}

theorem common_launch {w w' : Total} {U U' : MaxwellGroup.State}
    (v₀ : Initialized v H x y e 1 P.A P₀ R Λ₀ w U)
    (v₁ : Initialized v H x y e 1 P.A P₀ R Λ₀ w' U') : w = w' ∧ U = U' := by
  constructor
  · apply Lp.ext
    filter_upwards [v₀.2.1,v₁.2.1] with z f g
    by_cases i : Dilation.back Λ₀ z.1 ∈ PhaseData.core v.R v.z
    · exact (f.1 i).trans (g.1 i).symm
    by_cases j : Dilation.back Λ₀ z.1 ∈ PhaseData.core v.S v.w
    · exact (f.2.1 ⟨j,i⟩).trans (g.2.1 ⟨j,i⟩).symm
    exact (f.2.2 j).trans (g.2.2 j).symm
  apply Lp.ext
  filter_upwards [v₀.2.2.1,v₁.2.2.1] with y f g
  exact f.trans g.symm

/-- Arbitrarily fine regularizations on a single fixed winding yield
a local weak solution through every time strictly below the limiting
stop. The launch data are shared across the sequence. -/
theorem StoppedRun.fixed
    (m : MemLp (H ∘ Dilation.back Λ₀) 2 volume)
    (cH : Measurable (H ∘ Dilation.back Λ₀))
    (thin : Tendsto ε atTop (𝓝 0))
    (b : LaunchCap.Bounds v H C₀)
    (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L
      (Sensors.radial _ d F hi) Λ₀ (k n) h (δ n) amp)
    (same : ∀ n, (r n).w = (r 0).w)
    (unit : ∀ n, (k n).UnitAt (ε n)) (ph : ∀ n, ε n ≤ 1)
    (ct : ∀ i, ContinuousOn (rate i) (Ioi 0)) (pr : ∀ i, ∀ v > 0, 0 ≤ rate i v)
    (pd : ∀ n, 0 < δ n) (pl : 0 < L) (ps : 0 < S)
    (reach : ∀ s < S, ∀ᶠ n in atTop, s ≤ (r n).time)
    (sing : Sample.Singular L rate) (lim : Tendsto δ atTop (𝓝 0)) :
    ∃ Y z g, Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L
        (stopBudget P T N) (fun _ => 0) (Sensors.radial _ d F hi) P Y z g ∧
      LocalDynamics (Sensors.radial _ d F hi) a.p P masses (charges e) rate S L g
        (⇑(r 0).w) (⇑(r 0).u₀) (H ∘ Dilation.back Λ₀) := by
  obtain ⟨Y,z,g,w⟩ := StoppedRun.sample (amp:=fun _ => amp) (Λ:=fun _ => Λ₀)
    b r unit ph ct pr pd pl ps reach (fun _ => 0)
  have e n := common_launch (P := P) (r n).nominal (r 0).nominal
  have box (n) : P.A+(r n).time*N ≤ P.A+T*N :=
    add_le_add_right (mul_le_mul_of_nonneg_right (r n).le (r n).source.safe.growth) _
  refine ⟨Y,z,g,w,?_⟩
  refine w.dynamics (src := fun n => (r n).source.prefix (r n).le)
    (M := fun _ => P.A) (N := fun _ => N) (Q := fun _ => Q) (R := fun n => Λ₀ * R)
    (δ := δ) (p := fun n => (r n).pos.le) (D := fun n => (r n).D)
    (x₀ := fun n => (r n).w) (u₀ := fun n => (r n).u₀)
    (u := fun n => prefixHistory (r n).le (r n).u)
    (fun n => (r n).pulse) box (fun _ => le_rfl) sing pd lim ?_ ?_ ?_
  · intro φ _
    simp only [same]
    exact Sample.initial_constant φ (r 0).w z
  · intro A _ b R _
    exact Transport.Background.fixed (D := fun n => (r (z n)).D)
      (k := k ∘ z) (ε := ε ∘ z) m cH (fun n => unit (z n))
      (thin.comp w.mono.tendsto_atTop) (fun n => (r (z n)).background) b R A
  intro A i b R' _
  refine ⟨(r 0).u₀,ae_of_all _ fun _ _ => rfl,?_⟩
  have cf n : P.A+(r n).time*N ≤ stopBudget P T N := (box n).trans (le_max_left _ _)
  apply w.response (src:=fun n => (r n).source.prefix (r n).le)
    (M:=fun _ => P.A) (N:=fun _ => N) (P:=fun _ => Q) (R:=fun _ => Λ₀ * R)
    (δ:=δ) (p:=fun n => (r n).pos.le) (D:=fun n => (r n).D)
    (x:=fun n => (r n).w) (Y:=fun n => (r n).u₀)
    (u:=fun n => prefixHistory (r n).le (r n).u)
    (fun n => (r n).pulse) (Ioo_subset_Ico_self i) unit thin cf
  simp only [show ∀ n, (r n).u₀ = (r 0).u₀ from fun n => (e n).2,
    neg_zero,MaxwellGroup.Kernel.moved_zero]
  exact tendsto_const_nhds

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
