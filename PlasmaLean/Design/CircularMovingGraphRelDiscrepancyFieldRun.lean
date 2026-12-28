/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyFieldNorm

/-! # Uniform bounds on all stopped winding field limits -/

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


open Pulse.Discrepancy Pulse.Transport
open Average (Spacetime)
variable {h : ∀ i, Measurable (rate i)} {Λ δ ε : ℕ → ℝ}
    {k : ℕ → MaxwellGroup.Kernel} {s : Sensors} {C₀ : ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

variable (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n) (amp n))

/-- Both components of an observation are controlled before the first stop.
The bound is uniform over the chosen observation centres and all prefix times. -/
theorem StoppedRun.field_ceiling (b : LaunchCap.Bounds v H C₀)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pt : 0 < T) (pl : Q < L) (sg : Pulse.Sample.Singular L rate)
    (large : Tendsto Λ atTop atTop) (unit : ∀ n, (k n).UnitAt (ε n)) (pd : ∀ n, 0 < δ n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc 0 (r n).time, ∀ y : Space,
      ‖((k n).observe (extend (r n).pos.le (prefixHistory (r n).le (r n).u) t) y,
        (r n).D.val t y)‖ ≤ B := by
  obtain ⟨B,_,pb,_,_,lifetime⟩ := StoppedRun.lifetime b wall pt pl h sg P N e
  refine ⟨B,pb,?_⟩
  filter_upwards [large.eventually lifetime] with n hn t ht y
  exact (observe_pair (k n) (r n).pos.le _ (r n).D (r n).pulse.evolution.field.real
    (b.background (unit n) (r n).background) t y).trans ((hn (unit n) (pd n) (r n)).2 t ht)

/-- Every local strong limit has the same essential bound, independently of
the comparison time, spatial section and translating centres. -/
theorem StoppedRun.field_bound (b : LaunchCap.Bounds v H C₀)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pt : 0 < T) (pl : Q < L) (sg : Pulse.Sample.Singular L rate)
    (large : Tendsto Λ atTop atTop) (unit : ∀ n, (k n).UnitAt (ε n)) (pd : ∀ n, 0 < δ n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (z : ℕ → ℕ), StrictMono z → ∀ (center : ℕ → Space)
      (J : ℝ), (∀ᶠ n in atTop, J ≤ (r (z n)).time) → ∀ (D : Set Space), IsCompact D →
      ∀ (Y : Spacetime → Values), IntegrableOn Y (sectionSet J D) →
      Tendsto (fun n => ∫ y in sectionSet J D, ‖observed k (fun n => (r n).pos.le)
        (fun n => prefixHistory (r n).le (r n).u) (fun n => (r n).D) center z n y - Y y‖)
          atTop (𝓝 0) → ∀ᵐ y ∂volume.restrict (sectionSet J D), ‖Y y‖ ≤ B := by
  obtain ⟨B,pb,bound⟩ := StoppedRun.field_ceiling r b wall pt pl sg large unit pd
  refine ⟨B,pb,?_⟩
  intro z hz center J reach D cp Y iy lim
  apply field_ae pb iy _ lim
  · filter_upwards [hz.tendsto_atTop.eventually bound,reach] with n hn hit
    filter_upwards [ae_restrict_mem (section_meas J cp.measurableSet)] with y hy
    exact hn y.fst ⟨hy.1.1.le,hy.1.2.le.trans hit⟩ (center (z n) + y.snd)
  · intro n
    obtain ⟨R,hR⟩ := cp.isBounded.subset_ball (0:Space)
    exact (observed_int n).mono_set (fun y hy => ⟨hy.1, show y.snd ∈ ball 0 R from hR hy.2⟩)

/-- Local identification and uniform essential boundedness use a single representative
of the same response. The constant precedes the choice of time and observation ball. -/
theorem StoppedRun.bounded_limit (b : LaunchCap.Bounds v H C₀)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pt : 0 < T) (pl : Q < L) (sg : Pulse.Sample.Singular L rate)
    (large : Tendsto Λ atTop atTop) (unit : ∀ n, (k n).UnitAt (ε n)) (pd : ∀ n, 0 < δ n)
    {S C : ℝ} {center : ℕ → Space} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    (w : Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L C center s P F z g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {t : ℝ}, t < S → ∀ {a₀ : Space} {d : ℝ}
      {u₀ : MaxwellGroup.State} {I : ℝ → Space → MaxwellGroup.Fiber} {G : Space → Space},
      Background ((fun n => (r n).D) ∘ z) (center ∘ z) a₀ d t G →
      Pulse.Response (fun n => (r n).pos.le) k (fun n => prefixHistory (r n).le (r n).u)
        center z a₀ d t u₀ I →
      ∃ J : ℝ → MaxwellGroup.State, IntegrableOn J (Ioc 0 t) ∧
        (∀ᵐ s ∂volume.restrict (Ioc 0 t), ⇑(J s) =ᵐ[volume]
          (ball a₀ (d+1+t+1)).indicator (I s)) ∧
      ∃ Y : Spacetime → Values, Measurable Y ∧ IntegrableOn Y (window t a₀ d) ∧
        (∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ x ∂volume.restrict (ball a₀ d),
          Y (WithLp.toLp 2 (s,x)) = pair (forced u₀ (fun y => -J y) s) G x) ∧
        Tendsto (fun n => ∫ y in window t a₀ d, ‖observed k (fun n => (r n).pos.le)
          (fun n => prefixHistory (r n).le (r n).u) (fun n => (r n).D) center z n y - Y y‖)
          atTop (𝓝 0) ∧
        ∀ᵐ y ∂volume.restrict (window t a₀ d), ‖Y y‖ ≤ B := by
  obtain ⟨B,pb,bound⟩ := StoppedRun.field_ceiling r b wall pt pl sg large unit pd
  refine ⟨B,pb,?_⟩
  intro t lt a₀ d u₀ I G bg resp
  obtain ⟨J,j,hj,Y,my,iy,eq,lim⟩ := field_limit (D:=fun n => (r n).D) bg resp
  refine ⟨J,j,hj,Y,my,iy,eq,lim,field_ae pb iy observed_int lim ?_⟩
  filter_upwards [w.mono.tendsto_atTop.eventually bound,
    w.mono.tendsto_atTop.eventually (w.reach t lt)] with n hn hit
  filter_upwards [ae_restrict_mem window_meas] with y hy
  exact hn y.fst ⟨hy.1.1.le,hy.1.2.le.trans hit⟩ (center (z n) + y.snd)

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
