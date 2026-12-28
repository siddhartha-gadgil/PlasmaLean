/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorStatic
public import PlasmaLean.Design.CircularMovingGraphRelColumnInventorySide
public import PlasmaLean.Design.CircularMovingGraphRelCapStopControlled

/-! # Uniform exterior convergence at a translated fixed observation ball -/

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


open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Average (Spacetime)
variable {h : ∀ i, Measurable (rate i)} {Λ δ ε : ℕ → ℝ}
    {k : ℕ → MaxwellGroup.Kernel} {s : Sensors} {C₀ : ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

variable (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n) (amp n))

variable {A' J d : ℝ} {b : ℕ → Space} {center : Space} {Y : Pulse.Exterior.Profile}
    {V' : ℝ → Cell}


open Pulse.Discrepancy Pulse.Transport
variable {z : ℕ → ℕ} {u₀ : MaxwellGroup.State} {a₀ : Space} {R' T' : ℝ}
    {j₀ : ℝ → Space → Fiber} {G : ℝ → MaxwellGroup.State}

theorem StoppedRun.zero_state (n : ℕ) :
    MaxwellGroup.extend (r n).pos.le (prefixHistory (r n).le (r n).u) 0 = (r n).u₀ := by
  unfold MaxwellGroup.extend
  rw [projIcc_of_mem _ (show (0:ℝ) ∈ Icc 0 (r n).time from ⟨le_rfl,(r n).pos.le⟩),
    (r n).pulse.evolution.field.equation]
  exact MaxwellGroup.initial ..

theorem StoppedRun.frozen_wave
    (resp : Pulse.Response (fun n => (r n).pos.le) k (fun n => prefixHistory (r n).le (r n).u)
      b z a₀ R' T' u₀ j₀)
    (mat : ∀ᵐ t ∂volume.restrict (Ioc 0 T'), ⇑(G t) =ᵐ[volume]
      (ball a₀ (R'+1+T'+1)).indicator (j₀ t))
    (sub : ball center d ⊆ ball a₀ R') (pre : A' ≤ T')
    (ref : ReferenceCell a s P A' L Y V') (pa : 0 ≤ A') (le : A' ≤ T)
    (hit : ∀ᶠ n in atTop, A' ≤ (r (z n)).time) (size : d+A' < J) (pd : 0 ≤ d)
    (unit : ∀ n, (k n).UnitAt (ε n)) (pos : ∀ n, 0 < ε n)
    (lim : Tendsto ε atTop (𝓝 0)) (small : ∀ n, 0 < δ n)
    (away : ∀ᶠ n in atTop, closedBall (b (z n)+center) (J+ε (z n)) ⊆
      Dilation.back (Λ (z n)) ⁻¹' away v)
    (initial : Tendsto (fun n => phaseDistance (b (z n)) center J (r (z n)).w Y 0) atTop (𝓝 0))

    (hz : StrictMono z) :
    (∀ t ∈ Icc 0 A', ⇑(forced u₀ (fun s => -G s) t) =ᵐ[volume.restrict (ball center d)] ⇑u₀) ∧
    ∃ Z : ℕ → ℝ, Tendsto Z atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc 0 A',
      phaseDistance (b (z n)) center d ((r (z n)).f t) Y t ≤ Z n := by
  obtain ⟨Z,hZ,g⟩ := StoppedRun.exterior_cone (Λ := Λ ∘ z) (δ := δ ∘ z) (k := k ∘ z)
    (ε := ε ∘ z) (b := b ∘ z) (fun n => r (z n)) ref pa le hit size pd
    (fun n => unit (z n)) (fun n => pos (z n)) (lim.comp hz.tendsto_atTop)
    (fun n => small (z n)) away initial
  refine ⟨static_response pre resp sub hZ ?_ mat,Z,hZ,g.mono fun _ h t j => (h t j).1⟩
  filter_upwards [g,hit] with n hn j t ht
  rw [StoppedRun.zero_state r]
  have eq : MaxwellGroup.extend (r (z n)).pos.le (prefixHistory (r (z n)).le (r (z n)).u) t =
      prefixHistory le (r (z n)).u (projIcc 0 A' pa t) := by
    unfold MaxwellGroup.extend
    rw [projIcc_of_mem _ (Icc_subset_Icc_right j ht),projIcc_of_mem _ ht]
    rfl
  rw [eq]
  exact (hn t ht).2.1

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
