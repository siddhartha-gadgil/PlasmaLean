/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerSigned

/-! # Admissible sign tests decorated by a continuous observable -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Tally
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
  {g : Kinetic.State → ℝ} {U : Transition.Jet Kinetic.State}

def error (n : ℕ) := 2 * (1 / ((n:ℝ)+1))

theorem error_pos (n : ℕ) : 0 < error n := by unfold error; positivity

theorem error_limit : Tendsto error atTop (𝓝 0) := by
  simpa only [mul_zero] using! (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 2

theorem approx_mark (Y : SI.System W) (i : Fin 4)
    {E : Set Kinetic.State} (h : IsCompact E) (c : Continuous g)
    (k : ∀ s ∈ E, g s ∈ Icc (0:ℝ) 1) :
    ∃ u : ℕ → Transition.Jet Kinetic.State, (∀ n, u n ∈ tests Y i) ∧
      (∀ n s, s ∈ E → (u n).1 s ∈ Icc (0:ℝ) 1 ∧ (u n).1 s ≤ g s + error n) ∧
      ∀ s ∈ E, Tendsto (fun n => (u n).1 s) atTop (𝓝 (g s)) := by
  let f : C(Kinetic.State,ℝ) := ⟨fun s => min 1 (max 0 (g s)),
    continuous_const.min (continuous_const.max c)⟩
  have b (s : Kinetic.State) : f s ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  have z (s) (a : s ∈ E) : f s = g s := by
    simp [f,max_eq_right (k s a).1,min_eq_right (k s a).2]
  choose u m l using fun n : ℕ => bounded_test Y i h f b
    (by positivity : 0 < 1/((n:ℝ)+1))
  refine ⟨u,m,?_,?_⟩
  · intro n s a
    have e := (l n s a).2
    rw [z s a,abs_le] at e
    exact ⟨(l n s a).1,by unfold error; linarith⟩
  intro s a
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) error_limit
  rw [Real.dist_eq,← z s a]
  exact (l n s a).2

theorem icc_mul {r s : ℝ} (h : r ∈ Icc (0:ℝ) 1) (k : s ∈ Icc (0:ℝ) 1) :
    r * s ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg h.1 k.1,(mul_le_of_le_one_left k.1 h.2).trans k.2⟩

theorem select_mark (j : Chart A X) {K : Set Incident} (h : IsCompact K)
    (d : Cuts.Regular D) (Y : SI.System W) (i : Fin 4) (σ : ℝ)
    (c : Continuous g) (k : ∀ s ∈ chamber D Y i 0 10, g s ∈ Icc (0:ℝ) 1)
    (e : ∀ z ∈ K, g (Chart.mark X z) ∈ Icc (0:ℝ) 1) :
    ∃ u : ℕ → Transition.Jet Kinetic.State,
      (∀ n, u n ∈ tests Y i) ∧ (∀ n, admissible D Y i (u n)) ∧
      (∀ n s, s ∈ chamber D Y i 0 10 → (u n).1 s ≤ g s + error n) ∧
      (∀ n s, s ∈ K → (u n).1 (Chart.mark X s) ∈ Icc (0:ℝ) 1) ∧
      ∀ z ∈ K, Tendsto (fun n => j.speed i σ z * (u n).1 (Chart.mark X z)) atTop
        (𝓝 (max (j.speed i σ z) 0 * g (Chart.mark X z))) := by
  obtain ⟨u,m,r,t,w⟩ := j.selector h d Y i σ
  have a : IsCompact (chamber D Y i 0 10) :=
    isCompact_Icc.prod (d.bd.isCompact_closure.prod (isCompact_closedBall _ _))
  have b : ∀ s ∈ chamber D Y i 0 10 ∪ Chart.mark X '' K, g s ∈ Icc (0:ℝ) 1 := by
    rintro s (v|⟨z,b,rfl⟩)
    · exact k s v
    exact e z b
  obtain ⟨v,l,p,q⟩ := approx_mark Y i (a.union (h.image j.mark_cont)) c b
  refine ⟨_,fun n => (Kinetic.closed Y i).mul _ (m n) _ (l n),
    fun n s z => icc_mul (r n s z) (p n _ (Or.inl z)).1,
    fun n s z => (mul_le_of_le_one_left (p n _ (Or.inl z)).1.1 (r n s z).2).trans
      (p n _ (Or.inl z)).2,fun n s z =>
        icc_mul (t n s z) (p n _ (Or.inr ⟨s,z,rfl⟩)).1,?_⟩
  intro z a
  have o := (w z a).mul (q _ (Or.inr ⟨z,a,rfl⟩))
  simpa only [mul_assoc] using! o

end Tally

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
