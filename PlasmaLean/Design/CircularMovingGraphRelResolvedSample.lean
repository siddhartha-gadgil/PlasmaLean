/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedObserve

/-! # Half-open compactness for moving centres and moving widths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open LaunchCap Pulse RelJump
open Rel.Kernel.Local.Reaction
variable {τ β c e T P₀ R N Q L F S C₀ : ℝ} {P : Parameters}
    {v : Device τ β} {p : 0 ≤ T} {s : Sensors} {d : 0 ≤ P.A+T*N}
    {hi : Rel.Collision.A+7000 ≤ F} {rate : Fin 6 → ℝ → ℝ}
    {h : ∀ i, Measurable (rate i)} {δ ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
variable {Λ w : ℕ → ℝ} {pw : ∀ n, 0 < w n} {pΛ : ∀ n, 0 < Λ n} {f₀ : ℕ → Total}

/-- All observations, including the six species and all-time currents, on
one subsequence. Neither the centres nor the layer widths need be bounded. -/
theorem Run.sample (b : LaunchCap.Bounds v.v v.H C₀)
    (r : ∀ n, Run v (pw n) (pΛ n) e T p P P₀ R N Q L
      (Sensors.radial _ d F hi) (f₀ n) (k n) h (δ n))
    (unit : ∀ n, (k n).UnitAt (ε n)) (ph : ∀ n, ε n ≤ 1)
    (ct : ∀ i, ContinuousOn (rate i) (Ioi 0)) (pr : ∀ i, ∀ v > 0, 0 ≤ rate i v)
    (pd : ∀ n, 0 < δ n) (pl : 0 < L) (ps : 0 < S)
    (reach : ∀ s < S, ∀ᶠ n in atTop, s ≤ (r n).time)
    (center : ℕ → Space) :
    ∃ U z g, Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L
      (stopBudget P T N) center (Sensors.radial _ d F hi) P U z g := by
  have bd (n) : P.A+(r n).time*N ≤ P.A+T*N :=
    add_le_add_right (mul_le_mul_of_nonneg_right (r n).le (r n).source.safe.growth) _
  have ca (n) : (P.loss+shift P)*(P.A+(r n).time*N)+N ≤ stopBudget P T N :=
    (add_le_add_left (mul_le_mul_of_nonneg_left (bd n) (r n).source.safe.loss) _).trans
      (le_max_right _ _)
  have cf n := (bd n).trans (le_max_left (P.A+T*N) ((P.loss+shift P)*(P.A+T*N)+N))
  obtain ⟨U,u,j⟩ := KineticPath.throughout (fun n => (r n).pulse.kineticPath)
    ct pr pd cf ca pl (fun n => (r n).support) ps reach
  have a (r' : ℝ) (pr' : 0 ≤ r') :
      ∃ J : ℝ, ∀ n t, t ∈ Icc 0 (r n).time →
      (∫ x in ball (center n) r',
        ‖(E (k n) (r n).pos.le (prefixHistory (r n).le (r n).u)).val t x‖^2) +
      (∫ x in ball (center n) r',
        ‖(B (k n) (r n).pos.le (r n).D (prefixHistory (r n).le (r n).u)).val t x‖^2) ≤ J := by
    refine ⟨observedBudget C₀ T (stopBudget P T N) L e r',?_⟩
    intro n t _
    have pc := (add_nonneg (r n).source.safe.start.le
      (mul_nonneg (r n).pos.le (r n).source.safe.growth)).trans (cf n)
    have cap (s) (i : s ∈ Icc 0 (r n).time) : P.A+s*N ≤ stopBudget P T N :=
      (add_le_add_right (mul_le_mul_of_nonneg_right i.2 (r n).source.safe.growth) _).trans (cf n)
    exact ((r n).observed b (unit n) (ph n) pc cap (center n) r' pr' t).trans
      (observed_mono b.pos (r n).pos.le pc (r n).le)
  obtain ⟨z,hz,g,v,w,k⟩ := j center a
  have o := Observations.throughout (s:=Sensors.radial _ d F hi) (P:=P) (c := center) (fun n => (r n).pulse)
    bd (fun _ => le_rfl) reach hz (fun i n => (u i n).1) (fun i n => (u i n).2.2.1) v w
  exact ⟨U,z,g,hz,reach,fun n => (r n).support,fun i n => (u i n).1,fun i n => (u i n).2.1,
    fun i n => (u i n).2.2.1,fun i n => (u i n).2.2.2,v,w,k,o,
    o.regional Rel.Transfer.Window.alphaGate_smooth.continuous
      (Rel.Transfer.Window.outerGate_smooth F).continuous⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
