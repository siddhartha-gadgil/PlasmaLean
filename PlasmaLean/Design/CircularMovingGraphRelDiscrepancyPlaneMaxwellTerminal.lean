/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPlaneMaxwellRayTrace

/-! # Agreement of all electric and magnetic terminal traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Column Column.Change Column.Sheet Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open Cone (Tangent)
open scoped RealInnerProductSpace ContDiff ENNReal

variable {T e M P D Z L t : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

theorem driven_trace (ht : t ∈ Icc 0 T) :
    ∀ᵐ x : ℝ, r.Y (t,x) =
      (Line.electric 0 (normalCurrent r) (t,x), Line.magnetic 0 (normalCurrent r) (t,x)) := by
  let J := normalCurrent r
  have a := r.solution.identify
  have h : Line.Current J := r.solution.bounds.phase.bounded e L
  have u (i : Fin 3) : Continuous (fun z => (r.Y z).1 i) :=
    (PiLp.continuous_apply 2 _ i).comp r.Y.continuous.fst
  have v (i : Fin 3) : Continuous (fun z => (r.Y z).2 i) :=
    (PiLp.continuous_apply 2 _ i).comp r.Y.continuous.snd
  have a₁ := mode_trace (σ := 1) (h 0) ((u 0).add (v 1)) r.pt
    (a.mono fun z hz => by rw [Pi.add_apply,hz]; exact (Line.driven_modes J z).1) ht
  have a₂ := mode_trace (σ := -1) (h 0) ((u 0).sub (v 1)) r.pt
    (a.mono fun z hz => by rw [Pi.sub_apply,hz]; exact (Line.driven_modes J z).2.1) ht
  have a₃ := mode_trace (σ := 1) (h 1) ((u 1).sub (v 0)) r.pt
    (a.mono fun z hz => by rw [Pi.sub_apply,hz]; exact (Line.driven_modes J z).2.2.1) ht
  have a₄ := mode_trace (σ := -1) (h 1) ((u 1).add (v 0)) r.pt
    (a.mono fun z hz => by rw [Pi.add_apply,hz]; exact (Line.driven_modes J z).2.2.2.1) ht
  have a₅ := mode_trace (σ := 0) (h 2) (u 2) r.pt
    (a.mono fun z hz => by rw [hz]; exact (Line.driven_modes J z).2.2.2.2.1) ht
  have j : Line.Bounded (0 : ℝ × ℝ → ℝ) := ⟨measurable_const,0,by simp⟩
  have a₆ := mode_trace (σ := 0) j (v 2) r.pt
    (a.mono fun z hz => by
      rw [hz]
      simp only [Line.driven,Pi.zero_apply,integral_zero,neg_zero]
      exact (Line.driven_modes J z).2.2.2.2.2) ht
  filter_upwards [a₁,a₂,a₃,a₄,a₅,a₆] with x y₁ y₂ y₃ y₄ y₅ y₆
  simp only [Pi.add_apply,Pi.sub_apply] at y₁ y₂ y₃ y₄
  obtain ⟨d₁,d₂,d₃,d₄,d₅,d₆⟩ := Line.driven_modes J (t,x)
  simp only [Line.driven,Pi.zero_apply,integral_zero,neg_zero] at y₆
  change r.Y (t,x) = (Line.electric 0 J (t,x), Line.magnetic 0 J (t,x))
  refine Prod.ext ?_ ?_
  · ext i
    fin_cases i
    · change (r.Y (t,x)).1 0 = Line.electric 0 J (t,x) 0
      linarith only [d₁,d₂,y₁,y₂]
    · change (r.Y (t,x)).1 1 = Line.electric 0 J (t,x) 1
      linarith only [d₃,d₄,y₃,y₄]
    exact y₅.trans d₅.symm
  · ext i
    fin_cases i
    · change (r.Y (t,x)).2 0 = Line.magnetic 0 J (t,x) 0
      linarith only [d₃,d₄,y₃,y₄]
    · change (r.Y (t,x)).2 1 = Line.magnetic 0 J (t,x) 1
      linarith only [d₁,d₂,y₁,y₂]
    exact y₆.trans d₆.symm

theorem line_trace (ht : t ∈ Icc 0 T) :
    ∀ᵐ x : ℝ, Line.electric H (normalCurrent r) (t,x) = signalE r (t,x) ∧
      Line.magnetic H (normalCurrent r) (t,x) = signalB r (t,x) := by
  filter_upwards [driven_trace r ht] with x hx
  rw [signalE,signalB,hx]
  exact Line.split H (normalCurrent r) (t,x)

theorem terminal (c : Coordinates) (ht : t ∈ Icc 0 T) :
    ∀ᵐ x : Space,
      trace c (fun z => Line.electric H (normalCurrent r) (t,z)) x =
        c.vector (signalE r) (t,x) ∧
      trace c (fun z => Line.magnetic H (normalCurrent r) (t,z)) x =
        c.vector (signalB r) (t,x) := by
  filter_upwards [axis_ae c (line_trace r ht)] with x hx
  exact ⟨congrArg c.O.symm hx.1,congrArg c.O.symm hx.2⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
