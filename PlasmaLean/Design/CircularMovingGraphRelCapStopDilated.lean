/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapDilated
public import PlasmaLean.Design.CircularMovingGraphRelCapStopSample

/-! # Stopping smoothed pulses on a common field history -/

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

/-- The launch pattern, stopped controls, velocity observables and local
electromagnetic response use the same subsequence of physical runs. -/
theorem StoppedRun.dilated (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (growth : Tendsto Λ atTop atTop) (pos : ∀ n, 0 < Λ n)
    (thin : Tendsto ε atTop (𝓝 0))
    (b : LaunchCap.Bounds v H C₀)
    (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L
      (Sensors.radial _ d F hi) (Λ n) (k n) h (δ n))
    (unit : ∀ n, (k n).UnitAt (ε n)) (ph : ∀ n, ε n ≤ 1)
    (ct : ∀ i, ContinuousOn (rate i) (Ioi 0)) (pr : ∀ i, ∀ v > 0, 0 ≤ rate i v)
    (pd : ∀ n, 0 < δ n) (pl : 0 < L) (ps : 0 < S)
    (reach : ∀ s < S, ∀ᶠ n in atTop, s ≤ (r n).time)
    (center : ℕ → Space) :
    ∃ Y z g, ∃ (I J : Set Space) (Q₀ : Space → MaxwellGroup.Fiber),
      Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L
        (stopBudget P T N) center (Sensors.radial _ d F hi) P Y z g ∧
      ((∃ q w, Tendsto (reference (Λ ∘ z) (center ∘ z)) atTop (𝓝 q) ∧
        Pattern i o Ψ q w I J ∧ Q₀ = launchProfile v H q I J) ∨
       (Tendsto (fun n => ‖reference Λ center (z n)‖) atTop atTop ∧
        I = ∅ ∧ J = ∅ ∧ Q₀ = 0)) ∧
      (∀ b R, Tendsto (fun n => ∫ t in ball b R ×ˢ univ,
        ‖(r (z n)).w (PlanarCap.shifted (center (z n)) t) - particles x y 1 I J t‖^2 ∂ν)
          atTop (𝓝 0)) ∧
      ∀ t ∈ Ico 0 S, ∀ b R,
        ∃ V : MaxwellGroup.State, (∀ᵐ y, y ∈ ball b (R+1+t) → V y = Q₀ y) ∧
          Tendsto (fun n => localization b (R+1+t)
            (MaxwellGroup.Kernel.moved (-center (z n)) (r (z n)).u₀)) atTop
            (𝓝 (localization b (R+1+t) V)) ∧
          Response (fun n => (r n).pos.le) k (fun n => prefixHistory (r n).le (r n).u)
            center z b R t V (sourceMoment masses (charges e) L g) := by
  obtain ⟨Y,z,g,s⟩ := StoppedRun.sample b r unit ph ct pr pd pl ps reach center
  have cf (n) : P.A+(r n).time*N ≤ stopBudget P T N :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (r n).le (r n).source.safe.growth) _).trans
      (le_max_left _ _)
  obtain ⟨φ,I,J,Q₀,_,e⟩ := s.dilated (d:=1) (P₀:=P₀) (R₀:=R) (M:=P.A)
    (src:=fun n => (r n).source.prefix (r n).le) (N:=fun _ => N)
    (ρ:=fun _ => P.loss + shift P) (P:=fun _ => Q) (R:=fun n => Λ n * R)
    (δ:=δ) (p:=fun n => (r n).pos.le) (D:=fun n => (r n).D)
    (x₀:=fun n => (r n).w) (u₀:=fun n => (r n).u₀)
    (u:=fun n => prefixHistory (r n).le (r n).u)
    wall b growth pos (fun n => (r n).initial) unit thin (fun n => (r n).pulse) cf
    Rel.Transfer.Window.alphaGate_smooth.continuous (Rel.Transfer.Window.outerGate_smooth F).continuous
  exact ⟨Y,z ∘ φ,g,I,J,Q₀,e⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
