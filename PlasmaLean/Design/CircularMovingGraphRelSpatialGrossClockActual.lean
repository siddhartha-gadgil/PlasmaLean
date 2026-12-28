/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockMonotone

/-! # All measured channels admit a common compact observation window -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


/-- A nonempty spatial observation window, with no net current
outside a compact subset. The source may have either sign. -/
def Admitted (D : Set Space) (ρ S : ℝ → Space → ℝ) : Prop :=
  D.Nonempty ∧ ∃ W A J M, Window D W A J ∧ Channel W M ρ S J

theorem Admitted.chain (h : Admitted D ρ S) : Chain (box D) (Clock.total D ρ S) := by
  obtain ⟨a,_,_,_,_,w,h⟩ := h
  exact w.chain h a

structure Recorded (D : Set Space) (y : SI.System W) (g : Signals) : Prop where
  species : ∀ i, Admitted D (y.u i).number (y.source i)
  thermal : ∀ i, Admitted D ((y.u i).moment (SI.kinetic i)) (y.born i + y.work i)
  particles : ∀ i, Admitted D (g.count i) (g.consumption i)
  energy : Admitted D g.lab g.heating

end Gross.Clock

namespace Device
open Gross.Clock Gross.Cone

variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

variable {frac joules : ℝ}

theorem Record.window (rec : d.Record p o draw E₀ B₀ Z F r) {J : ℝ → Space → Space}
    (off : ∀ t ∈ I, ∀ᵐ z ∂volume, z ∉ collar d.v (SI.light*Λ) (SI.light*13) → J t z = 0) :
    Gross.Clock.Window p.E (Dilation.back (SI.light*Λ) ⁻¹' d.W)
      (collar d.v (SI.light*Λ) (SI.light*13)) J := by
  refine ⟨p.labels.cuts.reg_E,subset_closure.trans p.labels.wall,
    collar_compact _ (mul_pos light_pos rec.protected_core.positive) _,?_,off⟩
  refine Subset.trans ?_ p.buffer
  rw [MeteredRun.collar,← cthickening_closure (s:=Dilation.back (SI.light*Λ) ⁻¹' core d.v.S d.v.w)]
  exact cthickening_subset_of_subset _ (union_subset (frontier_subset_closure.trans
    (closure_mono (preimage_mono (subset_closure.trans d.v.nested)))) frontier_subset_closure)

theorem Record.admitted (rec : d.Record p o draw E₀ B₀ Z F r) :
    Gross.Clock.Recorded p.E r.system r.input.state.signals := by
  have ne : p.E.Nonempty := by
    by_contra! e
    have h : 0 < volume.real p.E := p.labels.cuts.geometry.pos
    simp [e] at h
  have mw := d.wall.wall.op.measurableSet.preimage (show Measurable (Dilation.back (SI.light*Λ))
    by unfold Dilation.back; fun_prop)
  obtain ⟨M,k,h⟩ := r.system.balances r.input.powers mw r.valid.reactions.toMoments
  constructor
  · intro i
    obtain ⟨N,g⟩ := r.system.particles i
    exact ⟨ne,_,_,_,_,rec.window (J:=r.system.flux i)
      (fun _ ht => (Net.off r ht).mono fun _ e j => (e j i).1),
      Channel.mk g (fun t _ => ae_of_all _ (number_speed r.system i t))⟩
  · intro i
    obtain ⟨N,g⟩ := r.system.energy i
    exact ⟨ne,_,_,_,_,rec.window (J:=r.system.energyFlux i)
      (fun _ ht => (Net.off r ht).mono fun _ e j => (e j i).2),
      Channel.mk g (fun t _ => ae_of_all _ (energy_speed r.system i t))⟩
  · intro i
    exact ⟨ne,_,_,_,_,rec.window (fun _ ht => Net.off_species r i ht),
      Channel.mk (h i) (fun t _ => ae_of_all _ (number_speed r.system (position i) t))⟩
  exact ⟨ne,_,_,_,_,rec.window (fun _ ht => Net.off_energy r ht),
    Channel.mk k (fun t _ => ae_of_all _ (lab_speed r.system t))⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
