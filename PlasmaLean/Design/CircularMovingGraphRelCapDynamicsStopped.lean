/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapStopDilated
public import PlasmaLean.Design.CircularMovingGraphRelCapDynamics

/-! # Dynamics of the translated limits of stopped windings -/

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

variable {amp : ℕ → ℝ}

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

open Rel.Mild.Pulse.Sample
open Rel.Average (Spacetime)

variable {center : ℕ → Space} {z : ℕ → ℕ} {I J : Set Space}
    {Q₀ : Space → Fiber} {H₀ : Space → Space}
    {Y : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}

theorem StoppedRun.dynamics
    (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L
      (Sensors.radial _ d F hi) (Λ n) (k n) h (δ n) (amp n))
    (s : Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L
      (stopBudget P T N) center (Sensors.radial _ d F hi) P Y z g)
    (sing : Singular L rate) (pd : ∀ n, 0 < δ n) (lim : Tendsto δ atTop (𝓝 0))
    (mi : MeasurableSet I) (mj : MeasurableSet J)
    (part : ∀ b R, Tendsto (fun n => ∫ t in ball b R ×ˢ univ,
      ‖(r (z n)).w (PlanarCap.shifted (center (z n)) t) - particles x y 1 I J t‖^2 ∂ν)
        atTop (𝓝 0))
    (inc : ∀ A ∈ Ioo 0 S, ∀ b R, 0 < R →
      Transport.Background ((fun n => (r n).D) ∘ z) (center ∘ z) b R A H₀)
    (response : ∀ A ∈ Ioo 0 S, ∀ b R, 0 < R →
      ∃ V : MaxwellGroup.State, (∀ᵐ y, y ∈ ball b (R+1+A) → V y = Q₀ y) ∧
        Response (fun n => (r n).pos.le) k (fun n => prefixHistory (r n).le (r n).u)
          center z b R A V (sourceMoment masses (charges e) L g)) :
    LocalDynamics (Sensors.radial _ d F hi) a.p P masses (charges e) rate S L g
      (particles x y 1 I J) Q₀ H₀ := by
  have box (n) : P.A+(r n).time*N ≤ P.A+T*N :=
    add_le_add_right (mul_le_mul_of_nonneg_right (r n).le (r n).source.safe.growth) _
  refine s.dynamics (src := fun n => (r n).source.prefix (r n).le)
    (M := fun _ => P.A) (N := fun _ => N) (Q := fun _ => Q) (R := fun n => Λ n * R)
    (δ := δ) (p := fun n => (r n).pos.le) (D := fun n => (r n).D)
    (x₀ := fun n => (r n).w) (u₀ := fun n => (r n).u₀)
    (u := fun n => prefixHistory (r n).le (r n).u)
    (fun n => (r n).pulse) box (fun _ => le_rfl) sing pd lim ?_ inc response
  intro φ j
  exact initial_dilated j (x₀ := fun n => (r n).w) (z := z) (c := center)
    (fun n => (r n).prepared.1.box) mi mj part

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
