/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelProductLimitPassage
public import PlasmaLean.Design.CircularMovingGraphRelAngularLimitWeak
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumLaw

/-! # Column kinetic balance along further subsequences -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open Kernel.Local.Reaction Pulse.Sample
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open Mild.Pulse Rel.Transfer


theorem split_path {q m : Fin 6 → ℝ} {T ρ M N P δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {p : 0 ≤ T} {D H : Flight.Field}
    {x₀ : Total} {f : ℝ → Total} {φ : Weight} {A : ℝ}
    (r : KineticPath a hr m pm p D H δ x₀ f)
    (h : Test φ) (d : ∀ i, ContDiff ℝ 1 (φ i)) (l : A ∈ Icc 0 T)
    (off : ∀ i y, φ i (A,y) = 0) :
    0 = Pulse.moment φ 0 x₀ +
      ((∫ t in (0:ℝ)..A, Pulse.moment φ t (a.spatial t (f t) - ρ • f t)) +
      (∫ t in (0:ℝ)..A, Pulse.moment φ t
        ((RelJump.multi hr δ).generator 1 δ (f t)))) +
      ∫ t in (0:ℝ)..A, Pulse.moment (stream m q D H φ) t (f t) := by
  have z : Pulse.moment φ A (f A) = 0 := by simp [Pulse.moment,Pulse.eval,off]
  have g : Continuous (fun t => (RelJump.multi hr δ).generator 1 δ (f t)) :=
    ((RelJump.multi hr δ).generator 1 δ).continuous.comp r.cont
  have j : Continuous (fun t => a.spatial t (f t) - ρ • f t) :=
    ((RelFiber.lift_gain ENNReal.one_ne_top a.joint a.lip a.zero T).along r.cont).sub
      (r.cont.const_smul ρ)
  have y := r.compact_identity d h.supp l
  simp_rw [z,Source.net,a.split,add_moment h] at y
  have i := h.continuous_moment j
  have o := h.continuous_moment g
  have x := (stream_test m q D H d h.supp pm).continuous_moment r.cont
  erw [intervalIntegral.integral_add ((i.add o).intervalIntegrable ..)
    (x.intervalIntegrable ..),intervalIntegral.integral_add (i.intervalIntegrable ..)
    (o.intervalIntegrable ..),← add_assoc] at y
  exact y

variable {S C L : ℝ} {τ : ℕ → ℝ} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {f : ℕ → ℝ → Total} {s : Sensors} {P : Parameters}
    {b : Calibrated} {q : Fin 6 → ℝ} {M N Q : ℕ → ℝ}
    {src : ∀ n, Source q (τ n) (P.loss + Sensors.shift P) (M n) (N n) (Q n)
      (Mild.combined P (s.theta b) (s.gain b P))}
    {φ : Weight} {A : ℝ} {m : Fin 6 → ℝ} {δ : ℕ → ℝ}
    {rate : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {p : ∀ n, 0 ≤ τ n} {D H : ℕ → Flight.Field}
    {x₀ : Total} {ι : ℕ → ℕ} {V : ℝ}

/-- Further subsequences used to identify the measured fields preserve both
the nonlinear collision term and the singular angular diffusion limit. -/
theorem passage (w : Sample τ f S L C (fun _ => 0) s P F z g)
    (run : ∀ n, KineticPath (src n) hr m pm (p n) (D n) (H n) (δ n) x₀ (f n))
    (box : ∀ n t, t ∈ Icc 0 (τ n) → Box s.v.M (f n t))
    (fuel : ∀ n t, t ∈ Icc 0 (τ n) → Capped fuels P.A (f n t))
    (ha : A ∈ Ioo 0 S) (h : Test φ) (c : ∀ i, ContDiff ℝ 2 (φ i))
    (endp : ∀ i y, φ i (A,y) = 0)
    (pd : ∀ n, 0 < δ n) (lim : Tendsto δ atTop (𝓝 0))
    (sing : Singular L rate) (i : StrictMono ι)
    (fly : Tendsto (fun n => ∫ t in (0:ℝ)..A, Pulse.moment
      (stream m q (D (z (ι n))) (H (z (ι n))) φ) t (f (z (ι n)) t)) atTop (𝓝 V)) :
    0 = Pulse.moment φ 0 x₀ + ((∫ t in (0:ℝ)..A, lawMoment s b P L g φ t) +
      angularLimit A L g φ rate) + V := by
  have j := w.weak_source_prefix (src:=src) p box fuel ha.1.le ha.2 h
  have a := w.weak_angular p ha h c hr sing pd lim
  have o : offsetTest 0 φ = φ := by ext i y; simp [offsetTest]
  simp only [o] at j a
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
    ((((j.add a).comp i.tendsto_atTop).const_add (Pulse.moment φ 0 x₀)).add fly)
  filter_upwards [(w.mono.comp i).tendsto_atTop.eventually (w.reach A ha.2)] with n hn
  exact split_path (run (z (ι n))) h (fun j => (c j).of_le (by norm_num))
    ⟨ha.1.le,hn⟩ endp

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
