/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyKato
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancySourcePulse
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActionField

/-! # Local translated comparison with the actual signed reaction and observed fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
open Average (Spacetime)

namespace Discrepancy

namespace Comparison

open Sample Transport

open Rel.Transfer Rel.Kernel.Local.Reaction

variable {T A L M N W : ℝ} {s : Sensors} {P : Parameters} {b : Calibrated}
    {f : ℝ → Total} {q : Fin 6 → ℝ} {F : Fin 6 → Spacetime → Space → ℝ}
    {a : Mild.Source q T (P.loss + Sensors.shift P) M N W
      (Mild.combined P (s.theta b) (s.gain b P))}
    {m : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {R δ : ℝ} {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T}

def values (k : MaxwellGroup.Kernel) (p : 0 ≤ T) (u : History T) (D : Flight.Field)
    (c : Space) (y : Spacetime) : Values :=
  (k.observe (extend p u y.fst) (c+y.snd),D.val y.fst (c+y.snd))

theorem actual_field (c : Space) (t : ℝ) :
    FieldsAt c t (E k p u) (B k p D u) (values k p u D c) := by
  filter_upwards with x
  rw [add_comm x c]
  exact ⟨rfl,rfl⟩

def start (c : Space) (u : Total) : Profile := fun i y => u (y.1+c,i,y.2)

def Tests (A : ℝ) (m q : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ) (δ : ℝ)
    (F₀ : Profile) (F Q : Fin 6 → Spacetime → Space → ℝ) (U : Spacetime → Values) :=
  ∀ {φ χ : Weight}, Probe A φ → (∀ i, ContDiff ℝ 1 (χ i)) → (∀ i, HasCompactSupport (χ i)) →
    0 ≤ launch φ χ F₀ + errors A m q rate δ U Q φ χ + pairing A m q rate δ U F φ χ

theorem actual (r : Mild.Pulse a h m pm k p D δ R x₀ u₀ u f)
    (pd : 0 < δ) (pa : 0 ≤ A) (le : A ≤ T) (box : M + A*N ≤ s.v.M) (fuel : M ≤ P.A)
    (mf : ∀ i, Measurable (Function.uncurry (F i)))
    (rep : ∀ i, Represents T i f (Function.uncurry (F i)))
    (cap : ∀ t ∈ Icc 0 A, ∀ᵐ y ∂Species.ν, y.2.2 ∉ closedBall 0 L → f t y = 0)
    (fast : s.w.χ = Window.alphaGate) (plateau : ∀ p ∈ closedBall (0:Space) L, s.v.χ p = 1)
    (c : Space) :
    ∃ Q, Law A L s P b (Discrepancy.moved c F) Q ∧
      Tests A m q rate δ (start c x₀) (Discrepancy.moved c F) Q (values k p u D c) := by
  obtain ⟨Q,j,y⟩ := Discrepancy.pulse r le box fuel mf rep cap fast plateau
  refine ⟨_,j.translated c,?_⟩
  intro φ χ w d g
  apply kato (c:=c) r pd le pa w d g
  · rw [r.initial]
    exact ae_of_all _ fun _ _ => ae_of_all _ fun _ => rfl
  · exact ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right le) le_rfl) (read_rep c rep)
  · exact read_rep c y
  exact ae_of_all _ fun t => actual_field c t

end Comparison

end Discrepancy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
