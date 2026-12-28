/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedCompleteRun
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyFieldRun
public import PlasmaLean.Design.CircularMovingGraphRelSpatialMeasure

/-! # Uniform field bounds on the fixed winding at every interior time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped ENNReal ContDiff RealInnerProductSpace
variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


open Pulse
variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₀ C₁ : ℝ}



variable {s : Sensors} {Λ : ℝ}
    (r : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol)

namespace CompleteRun

def path (n : ℕ) :=
  extend (r.run n).pos.le (prefixHistory (r.run n).le (r.run n).u)

theorem field_history {t : ℝ} (ht : t ∈ Ico 0 T) :
    Tendsto (fun n => r.path (r.z n) t) atTop
      (𝓝 (forced (r.run 0).u₀ (fun s => -r.J s) t)) := by
  have bd (n) : P.A+(r.run n).time*N ≤ P.A+T*N :=
    add_le_add_right (mul_le_mul_of_nonneg_right (r.run n).le (r.run n).source.safe.growth) _
  have init : Tendsto (fun n => (r.run n).u₀) atTop (𝓝 (r.run 0).u₀) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
      (common_launch (P := P) (r.run 0).nominal (r.run n).nominal).2)
  have j := r.sample.global_fields (src := fun n => (r.run n).source.prefix (r.run n).le)
    (M := fun _ => P.A) (N := fun _ => N) (R₀ := Λ * R)
    (δ := r.ε) (p := fun n => (r.run n).pos.le) (D := fun n => (r.run n).D)
    (x := fun n => (r.run n).w) (Y := fun n => (r.run n).u₀)
    (u := fun n => prefixHistory (r.run n).le (r.run n).u)
    (fun n => (r.run n).pulse) r.whole.timeInt r.whole.current bd r.unit r.thin init ht
  exact j.tendsto_at ⟨ht.1,le_rfl⟩

theorem pass_bound {B t : ℝ} (ht : t ∈ Ico 0 T)
    (b : ∀ n, ∀ s ∈ Icc 0 (r.run n).time, ∀ x, ‖(r.k n).observe (r.path n s) x‖ ≤ B) :
    ∀ᵐ x, ‖forced (r.run 0).u₀ (fun s => -r.J s) t x‖ ≤ B := by
  have c := MaxwellGroup.Kernel.blend_tendsto (fun n => r.unit (r.z n))
    (r.thin.comp r.sample.mono.tendsto_atTop) (r.field_history ht)
  obtain ⟨m,j,g⟩ := (tendstoInMeasure_of_tendsto_Lp c).exists_seq_tendsto_ae
  have reach := j.tendsto_atTop.eventually
    (r.sample.mono.tendsto_atTop.eventually (r.sample.reach t ht.2))
  filter_upwards [g,ae_all_iff.mpr (fun n => (r.k n).blend_observe (r.path n t))] with x tx hx
  apply le_of_tendsto tx.norm
  filter_upwards [reach] with n hn
  exact (congrArg norm (hx (r.z (m n)))).trans_le (b _ t ⟨ht.1,hn⟩ x)

end CompleteRun

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
