/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitPair

/-! # Weak convergence of the actual signed collision source -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Sample

variable {S C L : ℝ} {T : ℕ → ℝ} {c : ℕ → Space} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {f : ℕ → ℝ → Total} {s : Sensors} {P : Parameters} {K : Set Spacetime}
    {ψ : Spacetime → Species.Momentum → ℝ}
    {b : Calibrated} {q : Fin 6 → ℝ} {M N Q : ℕ → ℝ}
    {src : ∀ n, Source q (T n) (P.loss + Sensors.shift P) (M n) (N n) (Q n)
      (Mild.combined P (s.theta b) (s.gain b P))}
    {φ : Weight}

/-- The signed spatial operator occurring in the weak equation. -/
def netSpatial (src : ∀ n, Source q (T n) (P.loss + Sensors.shift P) (M n) (N n) (Q n)
    (Mild.combined P (s.theta b) (s.gain b P))) (f : ℕ → ℝ → Total) (n : ℕ) (t : ℝ) : Total :=
  (src n).spatial t (f n t) - (P.loss + Sensors.shift P) • f n t

/-- Pass to the physical weak source term on the actual common part of
the two time intervals. Kinetic tests may depend jointly on time, position,
momentum and species, including a nonzero initial value. -/
theorem weak_source (w : Sample T f S L C c s P F z g)
    (p : ∀ n, 0 ≤ T n) (box : ∀ n t, t ∈ Icc 0 (T n) → Box s.v.M (f n t))
    (fuel : ∀ n t, t ∈ Icc 0 (T n) → Capped fuels P.A (f n t))
    (ps : 0 ≤ S) (h : Test φ) :
    Tendsto (fun n => ∫ t in (0:ℝ)..min (T (z n)) S,
      moment (offsetTest (c (z n)) φ) t (netSpatial src f (z n) t)) atTop
      (𝓝 (∫ t in (0:ℝ)..S, lawMoment s b P L g φ t)) := by
  obtain ⟨m,k,j⟩ := region_bounds h S
  have d := w.source (src := src) p box fuel m k j (laboratory h _)
  rw [(w.law_integral b ps h).2.2]
  refine d.congr' (Eventually.of_forall fun n => ?_)
  let V := fun t x y => netSpatial src f (z n) t (x + c (z n),y)
  refine (remove_patch (p (z n)) ps φ V).trans ?_
  refine intervalIntegral.integral_congr fun t _ => ?_
  exact (offset_moment h (c (z n)) t (netSpatial src f (z n) t)).symm

/-- For tests vanishing after the limiting time, the upper endpoint need
not be shortened, even if some approximating pulses run longer. -/
theorem weak_source_full (w : Sample T f S L C c s P F z g)
    (p : ∀ n, 0 ≤ T n) (box : ∀ n t, t ∈ Icc 0 (T n) → Box s.v.M (f n t))
    (fuel : ∀ n t, t ∈ Icc 0 (T n) → Capped fuels P.A (f n t))
    (ps : 0 ≤ S) (h : Test φ) (off : ∀ i t, S ≤ t → ∀ y, φ i (t,y) = 0) :
    Tendsto (fun n => ∫ t in (0:ℝ)..T (z n),
      moment (offsetTest (c (z n)) φ) t (netSpatial src f (z n) t)) atTop
      (𝓝 (∫ t in (0:ℝ)..S, lawMoment s b P L g φ t)) := by
  refine (w.weak_source (src := src) p box fuel ps h).congr' ?_
  filter_upwards with n
  symm
  apply interval_cut (p (z n)) ps (fun _ _ => rfl)
  intro t l
  simp [moment,eval,offsetTest,fun i => off i t l]

end Sample

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
