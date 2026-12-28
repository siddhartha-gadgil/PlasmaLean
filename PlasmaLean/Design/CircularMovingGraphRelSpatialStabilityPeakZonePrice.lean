/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakZonePreset

/-! # A common path work bound for every homogeneous kinetic zone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {amp : ℕ → ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)} {Λ δ ε : ℕ → ℝ}
    {k : ℕ → MaxwellGroup.Kernel} {s : Sensors} {C₀ : ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {τ M P' D Z : ℝ} {B : ℝ → Space} {l₀ r₀ : Seed (charges e)}
    {C S : ℝ} {I O : Set Space} {y₀ w : Space} {c₀ : Coordinates}
    {b : ℕ → Space} {z ι : ℕ → ℕ} {G : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {g : SpaceSlots} {α : Fin 6 → ℝ}

variable {pN : 0 ≤ P.A+T*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
    {r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L (Sensors.radial _ pN F hi)
      (Λ n) (k n) h (δ n) (amp n)}
    {u : Realization τ e M P' D Z L a.p P rate B l₀ r₀}


namespace Stability.Peak

open SheetRun Pulse.Retarded.Timelike

variable {U₀ Y₀ : ℝ} {d : Space}

open Pulse.Retarded
open Rel.Transfer.Sensors (shift)

variable {X V₀ : ℝ}

open Rel.Kernel.Local.Reaction (commonParameters)

/-- The work allowance is chosen before the reaction constant and all six
angular coefficients, relying on a common kinetic parameter ceiling. -/
theorem zone_work (e : ℝ) (pt : 0 < T) (ten : T ≤ 10)
    {M₀ : ℝ} (pa : 0 ≤ M₀) (hQ : P₀ ≤ Q) (hn : 0 ≤ N) (U₀ : ℝ) (pv : 0 ≤ V₀) :
    ∃ X ≥ 0, ∀ {κ : ℝ} (hk : κ ∈ Icc (52000:ℝ) 52002), ∀ (α : Fin 6 → ℝ), (∀ i, 0 ≤ α i) →
      ∀ (rate : Fin 6 → ℝ → ℝ), rate = (fun i s => α i/s^3) →
      WorkLaw e T (commonParameters hk pa) P₀ N Q rate U₀ V₀ X := by
  let P := commonParameters (show (52000:ℝ) ∈ Icc (52000:ℝ) 52002 by constructor <;> norm_num) pa
  let K' := cutoff e P P₀ Q U₀
  have qa : Q ≤ K' := (le_max_left _ _).trans (le_max_right _ _)
  have ac : referenceCap e P.A P₀ U₀ 10 P ≤ K' := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Z,pz,price⟩ := uniform_resolved (A:=K') masses_pos (charges e)
    (stopBudget P T N) T (P.loss+shift P) pt
  have pb : 0 ≤ fieldPrice e P.A P₀ U₀ P := abs_nonneg _
  refine ⟨finalWork T (fieldPrice e P.A P₀ U₀ P) V₀ Z,by unfold finalWork; positivity,?_⟩
  intro κ hk α pos rate law
  let P := commonParameters hk pa
  have hq : P.q = 0.01 := rfl
  have h : ∀ i, Measurable (rate i) := by rw [law]; intro i; fun_prop
  intro K l j A B D₀ E₀ a c H v x y D R L p pN F hi h' w s hc ql al dl fl
    Λ δ ε amp k r large pl unit lim thin small decay pert reach speed slow
  obtain ⟨_,_,sl⟩ := cube_rates pos law L
  obtain ⟨J,_,_,_,_,life⟩ := StoppedRun.lifetime w.bd w.wall pt ql h sl P N e
  have s₀ := SheetRun.settings hc hq P₀ (le_refl P.A) e D dl pN hi
    (le_add_of_nonneg_right (mul_nonneg pt.le hn)) fl
  have cost : ∀ᶠ n in atTop, Tail.Budget (r n).pulse (stopBudget P T N) w.C₀ K' L T J := by
    filter_upwards [large.eventually life] with n data
    have l := data (unit n) (small n) (r n)
    refine ⟨(r n).caps w.bd ql.le (unit n) (small n),qa,?_,l.2⟩
    filter_upwards [(r n).prepared.1.momentum] with z hz q
    exact hz fun h => q (closedBall_subset_closedBall (hQ.trans qa) h)
  have init : ∀ᶠ n in atTop, FreeBound (k n) (r n).u₀ (r n).time V₀ := by
    filter_upwards [large.eventually w.free] with n b t ht
    exact b (r n).nominal (unit n) (thin n) t (Icc_subset_Icc_right (r n).le ht)
  refine price h L sl pb pv slow cost (fun n => (r n).prepared.2.2) unit thin init
    (fun _ hs => reach _ hs.2) ?_
  intro τ short
  exact stopped_resolved r w.bd w.wall pt ql large pl unit lim small decay pert
    w.mem w.cont pos law fl s₀ s.inner s.outer short (short.2.le.trans ten) dl
    s.start s.reach w.trace w.far thin reach w.jump ac al

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
