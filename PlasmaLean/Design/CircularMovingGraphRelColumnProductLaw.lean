/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnStreamingLimit
public import PlasmaLean.Design.CircularMovingGraphRelColumnTensorPassage
public import PlasmaLean.Design.CircularMovingGraphRelColumnTensorSource

/-! # The three-dimensional product equation for a measured kinetic limit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction
open Mild.Pulse (Sample Weight Test)
open Pulse.Transport
open Average (Spacetime)

variable {S C L A b : ℝ} {τ : ℕ → ℝ} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {f : ℕ → ℝ → Total} {s : Sensors} {P : Parameters}
    {D H : ℕ → Field} {X Y : ℝ × Space → Space} {ι : ℕ → ℕ}
    {m q : Fin 6 → ℝ} {φ : Weight}

open Planar

variable {e : ℝ} {d : Calibrated} {M N Q : ℕ → ℝ}
    {src : ∀ n, Source (charges e) (τ n) (P.loss + Sensors.shift P) (M n) (N n) (Q n)
      (Mild.combined P (s.theta d) (s.gain d P))}
    {δ : ℕ → ℝ} {rate : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (rate i)}
    {p : ∀ n, 0 ≤ τ n} {x₀ : Total}

theorem product_law (w : Sample τ f S L C (fun _ => 0) s P F z g)
    (run : ∀ n, Pulse.KineticPath (src n) hr masses masses_pos (p n) (D n) (H n)
      (δ n) x₀ (f n))
    (box : ∀ n t, t ∈ Icc 0 (τ n) → Box s.v.M (f n t))
    (fuel : ∀ n t, t ∈ Icc 0 (τ n) → Capped fuels P.A (f n t))
    (fast : s.w.χ = Rel.Transfer.Window.alphaGate)
    (plateau : ∀ y ∈ closedBall (0:Space) L, s.v.χ y = 1)
    (pd : ∀ n, 0 < δ n) (lim : Tendsto δ atTop (𝓝 0)) (sg : Pulse.Sample.Singular L rate)
    (ha : A ∈ Ioo 0 S) (i : StrictMono ι)
    (a : ∀ᵐ x ∂tube A (b+1),
      Tendsto (fun n => observation D H (z (ι n)) x) atTop (𝓝 (X x,Y x)))
    (h : Controlled D H A (b+1)) :
    ProductLaw 2 b A e L d P (fun i p => rate i ‖p‖) X Y (atPoint x₀) g := by
  intro v hv ψ c k endp loc
  have c₁ : ContDiff ℝ 1 ψ := c.of_le (by norm_num)
  have y := tensor_test hv c.continuous k
  have win : Windowed (tensor ψ v) 0 (b+1) := by
    apply tensor_window
    have r : tsupport ψ ⊆ (fun x : ℝ × Space => x.2) ⁻¹' closedBall (0:Space) b := by
      apply closure_minimal _ (isClosed_closedBall.preimage continuous_snd)
      exact fun z hz => mem_closedBall_zero_iff.mpr (loc z hz).le
    exact fun _ hz => closedBall_subset_ball (lt_add_one b) (r hz)
  obtain ⟨u,l⟩ := streaming_limit w ha masses_pos (charges e) (tensor_smooth hv (by simp) c₁)
    y win i a h
  have eq := passage w run box fuel ha y (tensor_smooth hv (by simp) c)
    (fun i x => tensor_terminal endp i x.1 x.2) pd lim sg i l
  obtain ⟨init,j⟩ := tensor_initial x₀ hv c.continuous k
  obtain ⟨srcInt,o⟩ := tensor_source w d ha fast plateau hv c.continuous k
  obtain ⟨ang,r⟩ := tensor_limit w ha.2.le hv c k hr sg
  rw [j,o,r] at eq
  let J := fun x : ℝ × Space => Pulse.Sample.cellLap (tensor ψ v) rate (WithLp.toLp 2 x)
    (cellsOf L g (WithLp.toLp 2 x))
  let U := reading masses (charges e) (tensor ψ v) X Y (density L g)
  have a' : (fun x => -transport3 v e (X x) (Y x) (fun i p => rate i ‖p‖)
      (cellsOf L g (WithLp.toLp 2 x)) ψ x) =ᵐ[strip A] -(U+J) := by
    filter_upwards [stopped_strip ha.2.le w.regional.states.2] with x hx
    exact congrArg Neg.neg (tensor_transport hx hv c₁ sg e (X x) (Y x) x)
  refine ⟨(u.add ang).neg.congr a'.symm,init,srcInt,?_⟩
  rw [integral_congr_ae a']
  simp only [Pi.neg_apply,Pi.add_apply,U,J]
  rw [integral_neg,integral_add u ang]
  linarith only [eq]

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
