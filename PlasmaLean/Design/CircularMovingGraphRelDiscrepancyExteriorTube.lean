/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRun
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyTubePrefix
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorPrefix
public import PlasmaLean.Design.CircularMovingGraphRelColumnInventorySide
public import PlasmaLean.Design.CircularMovingGraphRelCapStopControlled

/-! # Comparison on compact sets lying inside the axial strip -/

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

def Agreement (c₀ : Coordinates) (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (l₀ r₀ : Seed (charges e)) (Z : ℝ) (I O : Set Space) : Prop :=
  MeasurableSet I ∧ MeasurableSet O ∧
  ∀ J : Set Space, (∀ w ∈ J, |c₀.axial w| ≤ Z) →
    ∀ K : Set Space, ∀ᵐ w : Space, w ∈ J → ∀ i, ∀ᵐ v : Space, v ∈ K →
      particles x y 1 I O (w,i,v) = Translate.seedProfile l₀ r₀ Z i (c₀.reduced (w,v))

variable {n w : Space}

theorem inner_agreement (align : ∀ x, c₀.axial x = -⟪n,w+x⟫) :
    Agreement c₀ x y (plasmaSeed x e) (plasmaSeed y e) Z (insidePlane n w) univ :=
  ⟨(isOpen_lt continuous_const (continuous_const.inner (continuous_const.add continuous_id))).measurableSet,
    MeasurableSet.univ,fun J width => inner_match c₀ x y e (aligned_side c₀ align J) width⟩

theorem outer_agreement (align : ∀ x, c₀.axial x = -⟪n,w+x⟫) :
    Agreement c₀ x y (plasmaSeed y e) (vacuumSeed (charges e)) Z ∅ (insidePlane n w) :=
  ⟨MeasurableSet.empty,
    (isOpen_lt continuous_const (continuous_const.inner (continuous_const.add continuous_id))).measurableSet,
    fun J width => outer_match c₀ x y e (aligned_side c₀ align J) width⟩

namespace Data
variable (d : Data r c₀ u I O y₀ a₀ R' τ E m) {Y : ℝ}
    {m₀ : Fin 6 → Wedge.Remove.Domain → ℝ} {f₁ : Cone.Box}

theorem tube (pos : ∀ i, 0 ≤ α i) (law : ∀ i s, 0 < s → rate i s = α i/s^3)
    (fl : L ≤ F) (dl : Tendsto δ atTop (𝓝[>] 0))
    (agree : Agreement c₀ x y l₀ r₀ Z I O)
    (compact : IsCompact J) (width : ∀ w ∈ J, |w 2| ≤ Z)
    (sub : Rotate.physical c₀ J ⊆ ball a₀ R') (cap : L ≤ 2*W₀)
    (integ : IntegrableOn E (window τ a₀ R'))
    (conv : Tendsto (fun n => ∫ y in window τ a₀ R', ‖d.signal n y - E y‖) atTop (𝓝 0))
    (src : SourceRep τ L a.p P (linePhase u.b u.g) q₀)
    (price : Price c₀ u d.S (fun n => (r n).time) d.b (Sensors.radial _ pN F hi) d.F d.z q₀ κ)
    (bd : ∀ᵐ x ∂volume.restrict (sectionSet τ (Rotate.physical c₀ J)), ‖E x‖ ≤ Y)
    (hm : ∀ i, ∀ᵐ y ∂zone τ (Rotate.physical c₀ J) (2*W₀),
      Function.uncurry (m i) y = m₀ i (Rotate.change c₀ y))
    (hf : ∀ᵐ x ∂volume.restrict (sectionSet τ (Rotate.physical c₀ J)),
      fieldGap c₀ u E x = Wedge.Packet.gap f₁ (Rotate.point c₀ x)) :
    Rotate.Tube c₀ u J W₀ κ E (fun i => Function.uncurry (m i)) m₀ f₁ := by
  have cp : IsCompact (Rotate.physical c₀ J) := (Rotate.position c₀).isCompact_preimage.mpr compact
  have pref := d.comparison_prefix pos law fl dl cp sub cap integ conv src price
  have ini : Matched c₀ u τ (Rotate.physical c₀ J) (2*W₀) d.origin := d.origin_matched (W₀:=2*W₀) agree.1 agree.2.1
    (agree.2.2 (Rotate.physical c₀ J) (fun w hw => width (Rotate.position c₀ w) hw))
  exact pref.tube c₀ u pos law d.meas bd ini (fun i => (d.bound i).1) hm hf

end Data
end SheetRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
