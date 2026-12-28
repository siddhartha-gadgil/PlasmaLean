/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRun
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyTubePrefix
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorRealized
public import PlasmaLean.Design.CircularMovingGraphRelColumnInventorySide
public import PlasmaLean.Design.CircularMovingGraphRelCapStopControlled

/-! # Exterior identification along the common translated extraction -/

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

open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
namespace SheetRun
variable {τ M P' D Z : ℝ} {B : ℝ → Space} {l₀ r₀ : Seed (charges e)}
    {C : ℝ} {S : ℝ} {a₀ : Space} {R' T' : ℝ} {I O : Set Space} {y₀ : Space}

open Pulse.Discrepancy.Comparison Column.Change

variable {pN : 0 ≤ P.A+T*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
    {r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L (Sensors.radial _ pN F hi)
      (Λ n) (k n) h (δ n) (amp n)}
    {c₀ : Coordinates} {u : Realization τ e M P' D Z L a.p P rate B l₀ r₀}
    {E : Spacetime → Values} {m : Fin 6 → Spacetime → Space → ℝ}
    {J : Set Space} {α : Fin 6 → ℝ} {W₀ κ : ℝ} {q₀ : Fin 6 → ℝ × ℝ → Space → ℝ}

namespace Data
variable (d : Data r c₀ u I O y₀ a₀ R' τ E m)
include d

def signal (n : ℕ) := observed k (fun n => (r n).pos.le)
  (fun n => prefixHistory (r n).le (r n).u) (fun n => (r n).D) d.b d.z n

def origin (n : ℕ) := Comparison.start (d.b (d.z (d.ι n))) (r (d.z (d.ι n))).w

theorem origin_matched (mi : MeasurableSet I) (mo : MeasurableSet O)
    (agree : ∀ K : Set Space, ∀ᵐ w : Space, w ∈ J → ∀ i, ∀ᵐ v : Space, v ∈ K →
      particles x y 1 I O (w,i,v) = Translate.seedProfile l₀ r₀ Z i (c₀.reduced (w,v))) :
    Matched c₀ u τ J W₀ d.origin := by
  exact matched_particles c₀ u x y
    (w:=fun n => (r (d.z (d.ι n))).w) (center:=fun n => d.b (d.z (d.ι n)))
    mi mo agree (fun _ => ae_of_all _ fun _ _ => ae_of_all _ fun _ => rfl)
    (fun _ => (r _).prepared.1.box)
    (fun a b => (d.initial a b).comp d.mono.tendsto_atTop)

theorem comparison_prefix (pos : ∀ i, 0 ≤ α i) (law : ∀ i s, 0 < s → rate i s = α i/s^3)
    (fl : L ≤ F) (dl : Tendsto δ atTop (𝓝[>] 0))
    (compact : IsCompact J) (sub : J ⊆ ball a₀ R') (cap : L ≤ W₀)
    (integ : IntegrableOn E (window τ a₀ R'))
    (conv : Tendsto (fun n => ∫ y in window τ a₀ R', ‖d.signal n y - E y‖) atTop (𝓝 0))
    (src : SourceRep τ L a.p P (linePhase u.b u.g) q₀)
    (price : Price c₀ u d.S (fun n => (r n).time) d.b (Sensors.radial _ pN F hi) d.F d.z q₀ κ) :
    Prefix c₀ u d.S τ d.C W₀ J (fun n => (r n).time) (fun n => (r n).f) d.b
      (Sensors.radial _ pN F hi) d.F d.z d.ι d.g q₀ κ (δ ∘ d.z ∘ d.ι) (d.signal ∘ d.ι)
      E d.origin (fun i => Function.uncurry (m i)) := by
  refine ⟨le_rfl,d.time,cap,d.sample,src,price,?_,d.mono,d.weak,?_⟩
  · refine dynamics_of_window compact sub ?_ h (fun _ => d.small _)
      (dl.comp (d.sample.mono.tendsto_atTop.comp d.mono.tendsto_atTop))
      (fun n => observed_int (k:=k) (p:=fun n => (r n).pos.le) (D:=fun n => (r n).D) (a:=d.b) (z:=d.z) (u:=fun n => prefixHistory (r n).le (r n).u) (d.ι n)) integ (conv.comp d.mono.tendsto_atTop)
    intro i
    refine ⟨α i,(h i).comp measurable_norm,fun x _ hx => ?_⟩
    dsimp only
    rw [law i _ (norm_pos_iff.mpr hx)]
    exact ⟨div_nonneg (pos i) (by positivity),le_rfl⟩
  exact d.mono.tendsto_atTop.eventually
    (StoppedRun.eventually_comparison r d.sample d.small fl u.pt.le d.time)

end Data
end SheetRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
